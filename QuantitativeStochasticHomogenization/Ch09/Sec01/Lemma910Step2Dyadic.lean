import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Apply
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries

/-!
# Lemma 9.10, Step 2: the dyadic sum

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, (9.47) and AKM.txt 22800-22810 ("Combining the
previous two displays and (9.47)"): the integral is the sum of the `f(r, ·)` family and the `g_k`
families, `k ⩾ 0`; each centred family is `O_σ`, the `g_k` with geometric scales.

`osBound_abs_of_dyadic_l910`: if `Y₀ + ∑_{k<N} Y_k` is a.s. within `e_N → 0` of `I`,
`|Y₀ − E Y₀| ⩽ O_σ(B₀)`, `|Y_k − E Y_k| ⩽ O_σ(B 2^{−k})` and `|E I| ⩽ B_m`, then
`|I| ⩽ O_σ(B₀ + 2B + B_m/(log 2)^{1/σ})`. Lemma A.4 for the sum over `k`
(`osBound_tsum_of_summable_scale`) and the triangle inequality for `O_σ`, `σ ⩾ 1` (`osBound_add`).
The centring constants add up to `E I` (the partial sums converge in `L¹` since `e_N → 0`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- **The dyadic sum** (Step 2, (9.47) with the centring of Filled gap L910-S2d). -/
theorem osBound_abs_of_dyadic_l910 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 1 ≤ σ) {I Y₀ : Ω → ℝ} {Y : ℕ → Ω → ℝ} {e : ℕ → ℝ}
    {B₀ B Bm : ℝ} (hI : Integrable I P) (hY₀ : Integrable Y₀ P) (hY : ∀ k, Integrable (Y k) P)
    (hJ : ∀ N, ∀ᵐ a ∂P, |Y₀ a + ∑ k ∈ Finset.range N, Y k a - I a| ≤ e N)
    (he : Tendsto e atTop (𝓝 0))
    (h₀ : OsBound P (fun a => |Y₀ a - ∫ a', Y₀ a' ∂P|) σ B₀)
    (hk : ∀ k, OsBound P (fun a => |Y k a - ∫ a', Y k a' ∂P|) σ (B * (1 / 2) ^ k))
    (hBm : 0 < Bm) (hm : |∫ a, I a ∂P| ≤ Bm) :
    ∃ Z : Ω → ℝ, OsBound P Z σ (B₀ + 2 * B + Bm / Real.log 2 ^ σ⁻¹) ∧
      ∀ᵐ a ∂P, |I a| ≤ Z a := by
  have hB : 0 < B := by
    have := (hk 0).scale_pos
    simpa using this
  have hσ0 : 0 < σ := by linarith
  -- the sum over `k`
  have hgeo : HasSum (fun k : ℕ => B * (1 / 2) ^ k) (2 * B) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left B
    convert h using 1
    norm_num
    ring
  obtain ⟨hsum, hT⟩ := osBound_tsum_of_summable_scale (P := P) hσ
    (X := fun k a => |Y k a - ∫ a', Y k a' ∂P|) (fun k a => abs_nonneg _) hgeo.summable
    (by rw [hgeo.tsum_eq]; positivity) hk
  rw [hgeo.tsum_eq] at hT
  have hc : OsBound P (fun _ => Bm) σ (Bm / Real.log 2 ^ σ⁻¹) :=
    osBound_of_le_const measurable_const hσ0 hBm (ae_of_all _ fun _ => le_rfl)
  refine ⟨fun a => (|Y₀ a - ∫ a', Y₀ a' ∂P| + ∑' k, |Y k a - ∫ a', Y k a' ∂P|) + Bm,
    osBound_add (osBound_add h₀ hT hσ) hc hσ, ?_⟩
  -- the means
  set c₀ : ℝ := ∫ a', Y₀ a' ∂P
  set c : ℕ → ℝ := fun k => ∫ a', Y k a' ∂P
  have hmean : Tendsto (fun N => c₀ + ∑ k ∈ Finset.range N, c k) atTop (𝓝 (∫ a, I a ∂P)) := by
    have hle : ∀ N, |(c₀ + ∑ k ∈ Finset.range N, c k) - ∫ a, I a ∂P| ≤ e N := by
      intro N
      have hint : Integrable (fun a => Y₀ a + ∑ k ∈ Finset.range N, Y k a - I a) P :=
        (hY₀.add (integrable_finsetSum _ fun k _ => hY k)).sub hI
      have e1 : (c₀ + ∑ k ∈ Finset.range N, c k) - ∫ a, I a ∂P =
          ∫ a, (Y₀ a + ∑ k ∈ Finset.range N, Y k a - I a) ∂P := by
        have hS : Integrable (fun a => ∑ k ∈ Finset.range N, Y k a) P :=
          integrable_finsetSum _ fun k _ => hY k
        have hA : Integrable (fun a => Y₀ a + ∑ k ∈ Finset.range N, Y k a) P := hY₀.add hS
        rw [integral_sub hA hI, integral_add hY₀ hS, integral_finsetSum _ fun k _ => hY k]
      rw [e1]
      calc |∫ a, (Y₀ a + ∑ k ∈ Finset.range N, Y k a - I a) ∂P|
          ≤ ∫ a, |Y₀ a + ∑ k ∈ Finset.range N, Y k a - I a| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _a, e N ∂P := integral_mono_ae hint.abs (integrable_const _) (hJ N)
        _ = e N := by simp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun N => norm_nonneg _) (fun N => by rw [Real.norm_eq_abs]; exact hle N) he
  filter_upwards [hsum, ae_all_iff.2 hJ] with a hsa hJa
  have hIlim : Tendsto (fun N => Y₀ a + ∑ k ∈ Finset.range N, Y k a) atTop (𝓝 (I a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun N => norm_nonneg _) (fun N => by rw [Real.norm_eq_abs]; exact hJa N) he
  have hlim : Tendsto (fun N => |(Y₀ a - c₀) + ∑ k ∈ Finset.range N, (Y k a - c k)|) atTop
      (𝓝 |I a - ∫ a', I a' ∂P|) := by
    have h := (hIlim.sub hmean).abs
    refine h.congr fun N => ?_
    rw [Finset.sum_sub_distrib]
    ring_nf
  have hbound : |I a - ∫ a', I a' ∂P| ≤
      |Y₀ a - c₀| + ∑' k, |Y k a - ∫ a', Y k a' ∂P| := by
    refine le_of_tendsto' hlim fun N => ?_
    calc |(Y₀ a - c₀) + ∑ k ∈ Finset.range N, (Y k a - c k)|
        ≤ |Y₀ a - c₀| + |∑ k ∈ Finset.range N, (Y k a - c k)| := abs_add_le _ _
      _ ≤ |Y₀ a - c₀| + ∑ k ∈ Finset.range N, |Y k a - c k| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |Y₀ a - c₀| + ∑' k, |Y k a - ∫ a', Y k a' ∂P| := by
          gcongr
          exact hsa.sum_le_tsum _ fun k _ => abs_nonneg _
  calc |I a| ≤ |I a - ∫ a', I a' ∂P| + |∫ a', I a' ∂P| := by
        have := abs_add_le (I a - ∫ a', I a' ∂P) (∫ a', I a' ∂P)
        simpa using this
    _ ≤ _ := add_le_add hbound hm

end QSH
