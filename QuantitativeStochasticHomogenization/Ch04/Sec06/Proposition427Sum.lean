import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Proposition 4.27, Step 7: the sum of the dyadic terms

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 7 (pp. 187–188), the part (4.168) (pp. 187–188):
the terms `S_k = O_s(C)` are centered by Lemma A.9, `S̃_k := S_k - E S_k = 𝒪_s(C)`; by the unit
range of dependence `S_k` and `S_l` are independent for `|k - l| ≥ 5`, and Lemma A.12 on the five
subsequences `k ≡ l (mod 5)` gives `Σ_{k ≤ k*} S̃_k = O_s(C k*^{1/2}) = O_s(C + C log^{1/2}(R/r))`.

The lemmas are stated for abstract terms: `X k` measurable for the local σ-algebra `F(U k)` of a
set `U k`, with `|X k| ≤ O_s(θ)`, the sets `U k`, `U l` at distance larger than one when
`|k - l| ≥ K` (`K = 5` in the book).

* `centeredOsBound_sum_sub_integral_of_separated`: Lemma A.9 for each term, then Lemma A.12 in its
  colouring form (`centeredOsBound_sum_of_colouring`) with the `K` classes `k mod K`; this is the
  book's split into `K` subsequences, Lemma A.12 on each and the sum of the `K` bounds, with the
  constant `(2K)^{1/2} C n^{1/2}` of the same order.
* `sqrt_le_sqrt_two_mul_sqrt_log_div`: `k*^{1/2} ≤ 2^{1/2} (log(R/r)/log 2)^{1/2}` for
  `2^{k*-1} r ≤ R` and `2r ≤ R` (a fill: the book's `O_s(C k*^{1/2}) = O_s(C + C log^{1/2}(R/r))`).
* `osBound_sum_sub_integral_of_separated`: (4.168) in the form `X ≤ O_s(·)`, `-X ≤ O_s(·)` with
  the scale `C K^{1/2} θ (log(R/r)/log 2)^{1/2}`.
* `separatedByUnit_p427AdaptedAnnulus` (departure from the printed proof, erratum E-4.27-S6): the annuli
  `r 2^{k-3} ≤ |Q⁻¹x| ≤ r 2^{k+1}` of the metric of `ā` (`p427AdaptedAnnulus`) are at distance at
  least `2` for `k + 5 ≤ l` when `ā ≥ I` and `r ≥ 1`, so the printed `K = 5` subsequences apply.

The bound of the expectations `|Σ_k E S_k| ≤ C` (p. 188, by (4.167), (4.150), (3.106))
and the conclusion `Σ_k S_k = O_s(C + C log^{1/2}(R/r))` belong to the assembly of the proof.
-/

open MeasureTheory
open scoped Matrix

noncomputable section

namespace QSH

universe u

/-- Separation by more than one unit is symmetric. -/
theorem SeparatedByUnit.symm {d : ℕ} {U W : Set (Vec d)} (h : SeparatedByUnit U W) :
    SeparatedByUnit W U := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, fun x hx y hy => ?_⟩
  rw [euclideanNorm_sub_comm]
  exact h y hy x hx

/-- Two indices `k < l` in the same class mod `K` satisfy `k + K ≤ l`. -/
private theorem add_le_of_mod_eq_of_lt {K k l : ℕ} (h : l % K = k % K) (hkl : k < l) :
    k + K ≤ l := by
  have hdvd : K ∣ l - k := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hkl) hdvd
  omega

/-- **Step 7, (4.168), centered form** (pp. 187–188): for `s ∈ (1, 2]` there is `C(s)` such
that, if `|X k| ≤ O_s(θ)`, `X k` is measurable for `F(U k)`, and `U k`, `U l` are separated by more
than one unit for `|k - l| ≥ K`, then `Σ_{k < n} (X k - E X k) = 𝒪_s(C K^{1/2} θ n^{1/2})`.
Lemma A.9 centers each term; Lemma A.12 on the `K` subsequences `k ≡ l (mod K)` gives the sum. -/
theorem centeredOsBound_sum_sub_integral_of_separated {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {d : ℕ} (F : Set (Vec d) → MeasurableSpace Ω), HasUnitRange P F → Monotone F →
      ∀ (K n : ℕ), 0 < K → 0 < n → ∀ U : ℕ → Set (Vec d), (∀ k, MeasurableSet (U k)) →
      (∀ k l, k + K ≤ l → SeparatedByUnit (U k) (U l)) →
      ∀ (X : ℕ → Ω → ℝ) (θ : ℝ), (∀ k, Measurable (X k)) → (∀ k, Measurable[F (U k)] (X k)) →
      (∀ k, OsBound P (fun ω => |X k ω|) s θ) →
      CenteredOsBound P (fun ω => ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) s
        (C * Real.sqrt K * θ * Real.sqrt n) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_centeredOsBound_sub_integral hs1 hs2
  refine ⟨C₀ * Real.sqrt 2, mul_pos hC₀ (Real.sqrt_pos.2 two_pos), ?_⟩
  intro Ω _ P _ d F hF hmono K n hK hn U hU hsep X θ hXm hXloc hX
  have : NeZero n := ⟨hn.ne'⟩
  have hc := centeredOsBound_sum_of_colouring hF hmono (ι := Fin n) (κ := Fin K)
    (fun i => ⟨i.1 % K, Nat.mod_lt _ hK⟩) (fun i => hU i.1) ?_
    (X := fun i ω => X i.1 ω - ∫ ω', X i.1 ω' ∂P) (θ := fun _ => C₀ * θ)
    (fun i => (hXloc i.1).sub_const _) (fun i => h₀ P (X i.1) θ (hXm i.1) (hX i.1))
  · have hsum : (fun ω => ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) =
        fun ω => ∑ i : Fin n, (X i.1 ω - ∫ ω', X i.1 ω' ∂P) := by
      funext ω
      exact Finset.sum_range fun k => X k ω - ∫ ω', X k ω' ∂P
    have hθ : 0 ≤ C₀ * θ := (mul_pos hC₀ (hX 0).2.2.1).le
    have hscale : Real.sqrt (2 * (Fintype.card (Fin K) : ℝ)) *
        Real.sqrt (∑ _i : Fin n, (C₀ * θ) ^ 2) =
          C₀ * Real.sqrt 2 * Real.sqrt K * θ * Real.sqrt n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hθ]
      ring
    rw [hsum, ← hscale]
    exact hc
  · intro i j hij hc
    have hmod : i.1 % K = j.1 % K := congrArg Fin.val hc
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hsep _ _ (add_le_of_mod_eq_of_lt hmod.symm h)
    · exact (hsep _ _ (add_le_of_mod_eq_of_lt hmod h)).symm

/-- **The number of dyadic scales** (fill for `O_s(C k*^{1/2}) = O_s(C + C log^{1/2}(R/r))`,
p. 188): if `2^{n-1} r ≤ R` and `2r ≤ R`, then `n^{1/2} ≤ 2^{1/2} (log(R/r)/log 2)^{1/2}`. -/
private theorem sqrt_le_sqrt_two_mul_sqrt_log_div {n : ℕ} (hn : 1 ≤ n) {r R : ℝ} (hr : 0 < r)
    (h2 : 2 * r ≤ R) (hnR : (2 : ℝ) ^ (n - 1) * r ≤ R) :
    Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt (Real.log (R / r) / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRr : (2 : ℝ) ≤ R / r := by rw [le_div_iff₀ hr]; exact h2
  have hpow : (2 : ℝ) ^ (n - 1) ≤ R / r := by rw [le_div_iff₀ hr]; exact hnR
  have h1 : Real.log 2 ≤ Real.log (R / r) := Real.log_le_log two_pos hRr
  have hn1 : ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (R / r) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  rw [Nat.cast_sub hn, Nat.cast_one] at hn1
  have hL1 : 1 ≤ Real.log (R / r) / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have hLn : (n : ℝ) - 1 ≤ Real.log (R / r) / Real.log 2 := by rw [le_div_iff₀ hl2]; exact hn1
  rw [← Real.sqrt_mul two_pos.le]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Step 7, (4.168)** (pp. 187–188): for `s ∈ (1, 2]` there is `C(s)` such that, under the
hypotheses of `centeredOsBound_sum_sub_integral_of_separated` and with `n = k*` scales,
`2^{k*-1} r ≤ R`, `2r ≤ R`, the centered sum `Y = Σ_{k < k*} (X k - E X k)` satisfies
`Y = O_s(C K^{1/2} θ (log(R/r)/log 2)^{1/2})`, that is `Y ≤ O_s(·)` and `-Y ≤ O_s(·)`. -/
theorem osBound_sum_sub_integral_of_separated {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {d : ℕ} (F : Set (Vec d) → MeasurableSpace Ω), HasUnitRange P F → Monotone F →
      ∀ (K n : ℕ), 0 < K → 0 < n → ∀ U : ℕ → Set (Vec d), (∀ k, MeasurableSet (U k)) →
      (∀ k l, k + K ≤ l → SeparatedByUnit (U k) (U l)) →
      ∀ (X : ℕ → Ω → ℝ) (θ : ℝ), (∀ k, Measurable (X k)) → (∀ k, Measurable[F (U k)] (X k)) →
      (∀ k, OsBound P (fun ω => |X k ω|) s θ) → ∀ r R : ℝ, 0 < r → 2 * r ≤ R →
      (2 : ℝ) ^ (n - 1) * r ≤ R →
      OsBound P (fun ω => ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) s
          (C * Real.sqrt K * θ * Real.sqrt (Real.log (R / r) / Real.log 2)) ∧
        OsBound P (fun ω => -∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) s
          (C * Real.sqrt K * θ * Real.sqrt (Real.log (R / r) / Real.log 2)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := centeredOsBound_sum_sub_integral_of_separated.{u} hs1 hs2
  have h8 : 0 < (8 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(8 : ℝ) ^ s⁻¹ * 4 * C₁ * Real.sqrt 2, by positivity, ?_⟩
  intro Ω _ P _ d F hF hmono K n hK hn U hU hsep X θ hXm hXloc hX r R hr h2 hnR
  have hc := h₁ P F hF hmono K n hK hn U hU hsep X θ hXm hXloc hX
  have hθ : 0 ≤ θ := (hX 0).2.2.1.le
  have hsq := sqrt_le_sqrt_two_mul_sqrt_log_div hn hr h2 hnR
  have hle : (8 : ℝ) ^ s⁻¹ * (4 * (C₁ * Real.sqrt K * θ * Real.sqrt n)) ≤
      (8 : ℝ) ^ s⁻¹ * 4 * C₁ * Real.sqrt 2 * Real.sqrt K * θ *
        Real.sqrt (Real.log (R / r) / Real.log 2) := by
    have hk : 0 ≤ (8 : ℝ) ^ s⁻¹ * 4 * C₁ * Real.sqrt K * θ := by positivity
    have := mul_le_mul_of_nonneg_left hsq hk
    calc (8 : ℝ) ^ s⁻¹ * (4 * (C₁ * Real.sqrt K * θ * Real.sqrt n))
        = (8 : ℝ) ^ s⁻¹ * 4 * C₁ * Real.sqrt K * θ * Real.sqrt n := by ring
      _ ≤ _ := this
      _ = _ := by ring
  exact ⟨hc.osBound_and_neg.1.mono_scale hle, hc.osBound_and_neg.2.mono_scale hle⟩

/-- Departure from the printed proof (erratum E-4.27-S6): the annuli of the metric of `ā` (`Q = ā^{1/2}`) that hold
the sets `Ã_k` of the `k`-th dyadic term, `r 2^{k-3} ≤ |Q⁻¹x| ≤ r 2^{k+1}`, in place of the printed
Euclidean annuli. -/
def p427AdaptedAnnulus {d : ℕ} (Q : Mat d) (r : ℝ) (k : ℕ) : Set (Vec d) :=
  {x | r * 2 ^ k ≤ 8 * euclideanNorm (Q⁻¹ *ᵥ x) ∧ euclideanNorm (Q⁻¹ *ᵥ x) ≤ 2 * r * 2 ^ k}

/-- Departure from the printed proof (erratum E-4.27-S6): the annuli of the metric of `ā` are measurable. -/
theorem measurableSet_p427AdaptedAnnulus {d : ℕ} (Q : Mat d) (r : ℝ) (k : ℕ) :
    MeasurableSet (p427AdaptedAnnulus Q r k) := by
  have hc : Continuous fun x : Vec d => euclideanNorm (Q⁻¹ *ᵥ x) :=
    euclideanNorm_continuous.comp (Matrix.mulVecLin Q⁻¹).continuous_of_finiteDimensional
  exact (measurableSet_le measurable_const (hc.measurable.const_mul 8)).inter
    (measurableSet_le hc.measurable measurable_const)

/-- Departure from the printed proof (erratum E-4.27-S6): **unit range of dependence between the dyadic terms**
(p. 188, "independent for `|k - l| ≥ 5`"): if `|Q⁻¹v| ≤ |v|` (that is `ā ≥ I`) and
`r ≥ 1`, the annuli of the metric of `ā` with indices `k + 5 ≤ l` are at distance at least `2`. -/
theorem separatedByUnit_p427AdaptedAnnulus {d : ℕ} {Q : Mat d}
    (hQ : ∀ v : Vec d, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) {r : ℝ} (hr : 1 ≤ r)
    {k l : ℕ} (hkl : k + 5 ≤ l) :
    SeparatedByUnit (p427AdaptedAnnulus Q r k) (p427AdaptedAnnulus Q r l) := by
  refine ⟨2, one_lt_two, fun x hx y hy => ?_⟩
  have htri := euclideanNorm_sub_le_sub_add (Q⁻¹ *ᵥ y) 0 (Q⁻¹ *ᵥ x)
  rw [sub_zero, sub_zero, ← Matrix.mulVec_sub] at htri
  have hyx := (hQ (y - x)).trans_eq (euclideanNorm_sub_comm y x)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have h2l : (2 : ℝ) ^ k * 32 ≤ 2 ^ l := by
    calc (2 : ℝ) ^ k * 32 = 2 ^ (k + 5) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ one_le_two hkl
  have hrl : r * (2 ^ k * 32) ≤ r * 2 ^ l := mul_le_mul_of_nonneg_left h2l (by linarith)
  have hrk : 1 ≤ r * 2 ^ k := one_le_mul_of_one_le_of_one_le hr h2k
  linarith [hx.2, hy.1]

end QSH
