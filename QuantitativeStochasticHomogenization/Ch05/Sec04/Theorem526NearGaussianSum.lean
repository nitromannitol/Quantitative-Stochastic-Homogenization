import QuantitativeStochasticHomogenization.Ch05.Sec04.NearGaussianAlgebra
import QuantitativeStochasticHomogenization.AppA.OsNotationCountable

/-!
# Theorem 5.26, step 10: Lemma 5.28 for a countable sum

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, after (5.125): "by an immediate generalization of Lemma 5.28",
`r^{-d/2} Σ_{z ∈ r^κ ℤ^d} g(z, r) ∫_{□̃_{r^κ}(z)} J₁^{(δ)}(y, r^{η₁}) dy` is
`N(r^{-(1-κ)d} Σ_z g²(z, r) σ², λ₂, r^{-(1-κ)d} Σ_z g²(z, r) c)`.

The sum runs over the countable lattice `r^κ ℤ^d`. For finitely many independent summands with
unequal variances this is `lemma_5_28_sum`. For the countable sum (`isNearGaussian_tsum_526`) the
sum is cut into a finite part and a tail; when the tail is `O_s(θ)` with `θ` as small as wanted
(Lemma A.12 gives this for the blocks of Theorem 5.26), Lemma 5.30 adds it to the finite part,
and the variance of the finite part is moved to the full variance by
`IsNearGaussian.of_add_variance`. The result holds at `λ₁/2` with the constant `Σ c_i + ε` for
every `ε > 0`, which is enough for the conclusion of the proof (`N(σ²‖f‖², λ₂, 3c)`).

We also record that a centered bound `X = 𝒪_s(θ)` forces `E[X] = 0`
(`CenteredOsBound.integral_eq_zero_526`), from `e^x ≥ 1 + x` and the bound near `t = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A centered bound has mean zero**: if `X = 𝒪_s(θ)` in the sense of `CenteredOsBound`, then
`E[X] = 0`. -/
theorem CenteredOsBound.integral_eq_zero_526 [IsProbabilityMeasure P] {X : Ω → ℝ} {s θ : ℝ}
    (h : CenteredOsBound P X s θ) : ∫ ω, X ω ∂P = 0 := by
  have hint : Integrable X P := h.memLp_two.integrable one_le_two
  obtain ⟨-, hs1, hs2, hθ, hb⟩ := h
  set M : ℝ := θ⁻¹ * ∫ ω, X ω ∂P with hMdef
  have hp2 : 2 ≤ s / (s - 1) := two_le_div_sub_one hs1 hs2
  -- `t M ≤ 2 t²` for `|t| ≤ 1`
  have key : ∀ t : ℝ, |t| ≤ 1 → t * M ≤ 2 * t ^ 2 := by
    intro t ht
    obtain ⟨hi, hle⟩ := hb t
    have hmax : max (t ^ 2) (|t| ^ (s / (s - 1))) = t ^ 2 := by
      refine max_eq_left ?_
      calc |t| ^ (s / (s - 1)) ≤ |t| ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht zero_le_two hp2
        _ = t ^ 2 := by rw [Real.rpow_two, sq_abs]
    rw [hmax] at hle
    have hlow : 1 + t * M ≤ ∫ ω, Real.exp (t * (θ⁻¹ * X ω)) ∂P := by
      have h1 : ∫ ω, (1 + t * (θ⁻¹ * X ω)) ∂P = 1 + t * M := by
        rw [integral_add (integrable_const _) ((hint.const_mul _).const_mul _), integral_const,
          integral_const_mul, integral_const_mul]
        simp [hMdef]
      rw [← h1]
      exact integral_mono ((integrable_const _).add ((hint.const_mul _).const_mul _)) hi
        fun ω => by
          have := Real.add_one_le_exp (t * (θ⁻¹ * X ω))
          dsimp only
          linarith
    have hexp : Real.exp (t ^ 2) - 1 ≤ 2 * t ^ 2 := by
      have ht2 : |t ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg t), ← sq_abs]
        nlinarith [abs_nonneg t]
      have := Real.abs_exp_sub_one_le ht2
      rw [abs_of_nonneg (sq_nonneg t)] at this
      linarith [le_abs_self (Real.exp (t ^ 2) - 1)]
    linarith
  -- hence `M = 0`
  have hle : ∀ ε : ℝ, 0 < ε → M ≤ ε ∧ -ε ≤ M := by
    intro ε hε
    set t : ℝ := min (ε / 2) 1 with htdef
    have ht0 : 0 < t := lt_min (by linarith) one_pos
    have ht1 : t ≤ 1 := min_le_right _ _
    have htε : t ≤ ε / 2 := min_le_left _ _
    have h1 := key t (by rw [abs_of_pos ht0]; exact ht1)
    have h2 := key (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht1)
    constructor
    · have : M ≤ 2 * t := by nlinarith
      linarith
    · have : -(2 * t) ≤ M := by nlinarith
      linarith
  have hM : M = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_of_forall_pos_le_add fun ε hε => ?_)
    · linarith [(hle ε hε).1]
    · linarith [(hle ε hε).2]
  rw [hMdef] at hM
  exact (mul_eq_zero.1 hM).resolve_left (inv_ne_zero hθ.ne')

/-- **Lemma 5.28 for a countable sum** (the "immediate generalization" in the proof of
Theorem 5.26): let `Y_i`, `i ∈ ι`, be independent with `Y_i = N(v_i, λ₁, c_i)`, `v_i, c_i ≥ 0`
summable, and let `Σ_i Y_i(ω)` converge for every `ω`. If the tails
`Σ_i Y_i - Σ_{i ∈ G} Y_i` are `𝒪_s(θ)` for every `θ > 0` and all large finite `G`, then for every
`ε > 0`, `Σ_i Y_i = N(Σ_i v_i, λ₁/2, Σ_i c_i + ε)`. -/
theorem isNearGaussian_tsum_526 [IsProbabilityMeasure P] {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    {ι : Type*} {Y : ι → Ω → ℝ} (hind : iIndepFun Y P) (hY : ∀ i, Measurable (Y i))
    {v c : ι → ℝ} {l : ℝ} (hl : 0 < l) (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, 0 ≤ c i)
    (hvs : Summable v) (hcs : Summable c) (h : ∀ i, IsNearGaussian P (Y i) (v i) l (c i))
    (htail : ∀ θ : ℝ, 0 < θ → ∃ G₀ : Finset ι, ∀ G : Finset ι, G₀ ⊆ G →
      CenteredOsBound P (fun ω => ∑' i, Y i ω - ∑ i ∈ G, Y i ω) s θ)
    {ε : ℝ} (hε : 0 < ε) :
    IsNearGaussian P (fun ω => ∑' i, Y i ω) (∑' i, v i) (l / 2) (∑' i, c i + ε) := by
  classical
  obtain ⟨C5, hC5, h530⟩ := lemma_5_30 hs1 hs2 l
  set V : ℝ := ∑' i, v i with hVdef
  set Cs : ℝ := ∑' i, c i with hCsdef
  have hV0 : 0 ≤ V := tsum_nonneg hv
  have hCs0 : 0 ≤ Cs := tsum_nonneg hc
  -- the size of the tail
  set m : ℝ := min (1 / 2) (ε / (2 * (C5 * (1 + V + Cs)))) with hmdef
  have hK : 0 < C5 * (1 + V + Cs) := by positivity
  have hm0 : 0 < m := lt_min (by norm_num) (by positivity)
  have hm1 : m ≤ 1 / 2 := min_le_left _ _
  have hm2 : m ≤ ε / (2 * (C5 * (1 + V + Cs))) := min_le_right _ _
  set θ₂ : ℝ := m ^ 2 with hθ₂def
  have hθ₂0 : 0 < θ₂ := by positivity
  have hθ₂1 : θ₂ ≤ 1 / 2 := by nlinarith
  have hsq : Real.sqrt θ₂ = m := Real.sqrt_sq hm0.le
  set K : ℝ := (8 : ℝ) ^ s⁻¹ * 4 with hKdef
  have hK0 : 0 < K := by positivity
  obtain ⟨G₀, hG₀⟩ := htail (θ₂ / K) (div_pos hθ₂0 hK0)
  -- the tail of the variances
  obtain ⟨G₁, hG₁⟩ := (Metric.tendsto_atTop.1 hvs.hasSum) (ε / 2) (by linarith)
  set G : Finset ι := G₀ ∪ G₁ with hGdef
  have hVG := hG₁ G Finset.subset_union_right
  rw [Real.dist_eq] at hVG
  set VG : ℝ := ∑ i ∈ G, v i with hVGdef
  set CG : ℝ := ∑ i ∈ G, c i with hCGdef
  have hVG0 : 0 ≤ VG := Finset.sum_nonneg fun i _ => hv i
  have hCG0 : 0 ≤ CG := Finset.sum_nonneg fun i _ => hc i
  have hVGle : VG ≤ V := hvs.sum_le_tsum G fun i _ => hv i
  have hCGle : CG ≤ Cs := hcs.sum_le_tsum G fun i _ => hc i
  -- the finite part and the tail
  have hfin : IsNearGaussian P (fun ω => ∑ i ∈ G, Y i ω) (Real.sqrt VG ^ 2) l CG := by
    rw [Real.sq_sqrt hVG0]
    exact lemma_5_28_sum hind hY G (fun i _ => h i)
  have hT := hG₀ G Finset.subset_union_left
  have hT0 := hT.integral_eq_zero_526
  obtain ⟨hT1, hT2⟩ := hT.osBound_and_neg
  have eK : (8 : ℝ) ^ s⁻¹ * (4 * (θ₂ / K)) = θ₂ := by
    rw [hKdef]
    field_simp
  rw [eK] at hT1 hT2
  have h1 := h530 P (fun ω => ∑ i ∈ G, Y i ω) (fun ω => ∑' i, Y i ω - ∑ i ∈ G, Y i ω)
    (Real.sqrt VG) CG l θ₂ hCG0 le_rfl hθ₂0 hθ₂1 (Finset.measurable_sum G fun i _ => hY i)
    hfin hT1 hT2 hT0
  have e1 : (fun ω => (∑ i ∈ G, Y i ω) + (∑' i, Y i ω - ∑ i ∈ G, Y i ω)) =
      fun ω => ∑' i, Y i ω := funext fun ω => by ring
  rw [e1, Real.sq_sqrt hVG0, hsq, show VG = V + (VG - V) by ring] at h1
  refine (h1.of_add_variance).mono (by nlinarith) ?_
  -- the constant
  have hc1 : C5 * m * (1 + (V + (VG - V)) + CG) ≤ ε / 2 := by
    have e : V + (VG - V) = VG := by ring
    rw [e]
    calc C5 * m * (1 + VG + CG) ≤ C5 * m * (1 + V + Cs) := by gcongr
      _ = m * (C5 * (1 + V + Cs)) := by ring
      _ ≤ ε / (2 * (C5 * (1 + V + Cs))) * (C5 * (1 + V + Cs)) :=
          mul_le_mul_of_nonneg_right hm2 hK.le
      _ = ε / 2 := by field_simp
  have hc2 : |VG - V| / 2 ≤ ε / 2 := by linarith [hVG]
  linarith

end QSH
