import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneL2

/-!
# Proposition 5.14 on `W^{α,1}` tests: the evaluation

`mollifiedEval W f = lim_n W(ζ_{1/(n+1)} ∗ f)`. On a sample with ball bounds
`|W ψ| ≤ M_R` (tests `ψ` in `B_{R+1}` with `‖ψ‖_{W^{α,1}} ≤ 1`), the limit exists for every
`f ∈ W^{α,1}(ℝ^d)` with compact support: the mollified tests are Cauchy in `W^{α,1}` (`tendsto_wkpNorm_mollifierConv_sub` and
`WhiteNoiseSobolevOneGagliardo.lean`) and
`|W ψ| ≤ M_R ‖ψ‖_{W^{α,1}}` by homogeneity (`abs_eval_le_of_ballBound`). It extends `W`, is
bounded on each ball, linear ((5.21)), and satisfies (5.20) by the contraction
`wAlphaOneNorm_mollifiedTest_le` (`whiteNoiseEvaluation_of_ballBounds`). The evaluation by
density is the Filled gap marked on `tendsto_wkpNorm_mollifierConv_sub`, which this
extends to the evaluation of `W` against `f`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The evaluation of `W` against `f`**: `lim_n W(ζ_{1/(n+1)} ∗ f)` (`limUnder`). -/
def mollifiedEval (W : NoiseSample d) (f : Vec d → ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => W (mollifiedTest (1 / ((n : ℝ) + 1)) f)

theorem cauchySeq_of_edist_le_add {a : ℕ → ℝ} {D : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hD : Tendsto D atTop (𝓝 0)) {N₀ : ℕ}
    (h : ∀ n m, N₀ ≤ n → N₀ ≤ m → edist (a n) (a m) ≤ c * (D n + D m)) : CauchySeq a := by
  have hcD : Tendsto (fun n => c * D n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hD (Or.inr hc)
  refine EMetric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hcD.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  calc edist (a n) (a (max N₀ N₁)) ≤ c * (D n + D (max N₀ N₁)) :=
        h _ _ (le_of_max_le_left hn) (le_max_left _ _)
    _ = c * D n + c * D (max N₀ N₁) := mul_add _ _ _
    _ < ε / 2 + ε / 2 :=
        ENNReal.add_lt_add (hN₁ _ (le_of_max_le_right hn)) (hN₁ _ (le_max_right _ _))
    _ = ε := ENNReal.add_halves ε

theorem hasCompactSupport_of_tsupport_subset_ball {f : Vec d → ℝ} {r : ℝ}
    (h : tsupport f ⊆ ball 0 r) : HasCompactSupport f :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f)
    ((Metric.isBounded_ball (x := 0) (r := r)).subset fun x hx => by
      have hx' : euclideanNorm (x - 0) < r := h hx
      rw [sub_zero] at hx'
      rw [Metric.mem_ball, dist_zero_right]
      exact (mollifier_norm_le_euclideanNorm x).trans_lt hx')

/-- **Mollification is linear on compactly supported `L¹` functions.** -/
theorem mollifiedTest_smul_add {ε : ℝ} (hε : 0 < ε) {f h : Vec d → ℝ} (hf : Integrable f)
    (hfc : HasCompactSupport f) (hh : Integrable h) (hhc : HasCompactSupport h) (c : ℝ) :
    mollifiedTest ε (c • f + h) = c • mollifiedTest ε f + mollifiedTest ε h := by
  refine TestFunction.ext fun x => ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [coe_mollifiedTest hε ((hf.smul c).add hh).locallyIntegrable (hfc.smul_left.add hhc),
    coe_mollifiedTest hε hf.locallyIntegrable hfc, coe_mollifiedTest hε hh.locallyIntegrable hhc]
  simp only [mollifierConv_eq_integral_comp_sub, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, mul_left_comm _ c]
  rw [integral_add ((integrable_scaledMollifier_mul_comp hε hf x).const_mul c)
    (integrable_scaledMollifier_mul_comp hε hh x), integral_const_mul]

private theorem hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat

section BallBounds

variable {α : ℝ≥0} {W : NoiseSample d} {M : ℕ → ℝ}
  (hw : ∀ (R : ℕ) (ψ : NoiseTest d), tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1) →
    smoothSobolevOneNorm α ψ ≤ 1 → |W ψ| ≤ M R)
include hw

theorem edist_eval_le_of_ballBound {R : ℕ} {φ ψ : NoiseTest d}
    (hφ : tsupport (φ : Vec d → ℝ) ⊆ ball 0 (R + 1))
    (hψ : tsupport (ψ : Vec d → ℝ) ⊆ ball 0 (R + 1)) :
    edist (W φ) (W ψ) ≤
      ENNReal.ofReal (M R) * wAlphaOneNorm α (fun l => listDerivative l (φ - ψ)) := by
  rw [edist_dist, Real.dist_eq, ← map_sub]
  have hs : tsupport ((φ - ψ : NoiseTest d) : Vec d → ℝ) ⊆ ball 0 (R + 1) := fun x hx =>
    ((closure_mono (Function.support_sub _ _)).trans closure_union.subset hx).elim
      (fun h => hφ h) (fun h => hψ h)
  exact (abs_eval_le_of_ballBound (hw R) hs).2.2.trans
    (by gcongr; exact smoothSobolevOneNorm_le_wAlphaOneNorm α _)

theorem tendsto_mollifiedEval {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hg : IsWAlphaOne α f g) (hfc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => W (mollifiedTest (1 / ((n : ℝ) + 1)) f)) atTop
      (𝓝 (mollifiedEval W f)) := by
  obtain ⟨R, hR⟩ := exists_tsupport_subset_ball_nat hfc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_tsupport_mollifiedTest_subset
    hg.integrable.locallyIntegrable hfc hR hε tendsto_one_div_add_atTop_nhds_zero_nat)
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_add
    (c := ENNReal.ofReal (M R)) (N₀ := N₀) ENNReal.ofReal_ne_top
    (tendsto_wAlphaOneNorm_mollifierConv_sub hg hε
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n m hn hm => ?_))
  exact (edist_eval_le_of_ballBound hw (hN₀ n hn) (hN₀ m hm)).trans
    (by gcongr; exact wAlphaOneNorm_mollifiedTest_sub_le (hε n) (hε m) hg hfc)

/-- **`mollifiedEval` extends `W`** from the smooth tests. -/
theorem mollifiedEval_eq (φ : NoiseTest d) : mollifiedEval W φ = W φ := by
  have hg := isWAlphaOne_listDerivative α φ
  obtain ⟨R, hR⟩ := exists_tsupport_subset_ball_nat φ.hasCompactSupport
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_tsupport_mollifiedTest_subset
    hg.integrable.locallyIntegrable φ.hasCompactSupport hR hε
      tendsto_one_div_add_atTop_nhds_zero_nat)
  refine tendsto_nhds_unique (tendsto_mollifiedEval hw hg φ.hasCompactSupport) ?_
  rw [tendsto_iff_edist_tendsto_0]
  have hT := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M R))
    (tendsto_wAlphaOneNorm_mollifierConv_sub hg hε tendsto_one_div_add_atTop_nhds_zero_nat)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine (edist_eval_le_of_ballBound hw (hN₀ n hn) hR).trans_eq (congrArg _ ?_)
  exact wAlphaOneNorm_congr fun l hl => by
    rw [listDerivative_sub, listDerivative_mollifiedTest (hε n) hg φ.hasCompactSupport hl]

/-- **The bound on each ball**: `|E W f| ≤ M_R ‖f‖_{W^{α,1}}` for `f` supported in `B_{R+1}`. -/
theorem abs_mollifiedEval_le {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hg : IsWAlphaOne α f g) {R : ℕ} (hR : tsupport f ⊆ ball 0 (R + 1)) :
    |mollifiedEval W f| ≤ M R * (wAlphaOneNorm α g).toReal := by
  have hfc := hasCompactSupport_of_tsupport_subset_ball hR
  have hM : 0 ≤ M R := (abs_eval_le_of_ballBound (hw R) (ψ := 0) (by simp)).1
  have h : ENNReal.ofReal |mollifiedEval W f| ≤ ENNReal.ofReal (M R) * wAlphaOneNorm α g := by
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (tendsto_mollifiedEval hw hg hfc))) ?_
    filter_upwards [eventually_tsupport_mollifiedTest_subset hg.integrable.locallyIntegrable hfc
      hR hε tendsto_one_div_add_atTop_nhds_zero_nat] with n hn
    exact (abs_eval_le_of_ballBound (hw R) hn).2.2.trans (by
      gcongr
      exact (smoothSobolevOneNorm_le_wAlphaOneNorm α _).trans
        (wAlphaOneNorm_mollifiedTest_le (hε n) hg hfc))
  rwa [← ENNReal.ofReal_toReal (wAlphaOneNorm_ne_top hg), ← ENNReal.ofReal_mul hM,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM ENNReal.toReal_nonneg)] at h

/-- **(5.21)**: `E W (c f + h) = c E W f + E W h`. -/
theorem mollifiedEval_smul_add {f h : Vec d → ℝ} {gf gh : List (Fin d) → Vec d → ℝ}
    (hgf : IsWAlphaOne α f gf) (hfc : HasCompactSupport f) (hgh : IsWAlphaOne α h gh)
    (hhc : HasCompactSupport h) (c : ℝ) :
    mollifiedEval W (c • f + h) = c * mollifiedEval W f + mollifiedEval W h := by
  refine Tendsto.limUnder_eq ((((tendsto_mollifiedEval hw hgf hfc).const_mul c).add
    (tendsto_mollifiedEval hw hgh hhc)).congr fun n => ?_)
  rw [mollifiedTest_smul_add (hε n) hgf.integrable hfc hgh.integrable hhc, map_add, map_smul,
    smul_eq_mul]

/-- **The evaluation on a sample with ball bounds** : `mollifiedEval` satisfies
`WhiteNoiseEvaluation` at `(W, M)`. -/
theorem whiteNoiseEvaluation_of_ballBounds : WhiteNoiseEvaluation α mollifiedEval (W, M) := by
  have hM0 : 0 ≤ M 0 := (abs_eval_le_of_ballBound (hw 0) (ψ := 0) (by simp)).1
  refine ⟨mollifiedEval_eq hw, fun r _ => ⟨M ⌈r⌉₊, fun f g hg hf =>
    abs_mollifiedEval_le hw hg (hf.trans fun x hx => ?_)⟩,
    fun f h gf gh c hgf hfc hgh hhc => mollifiedEval_smul_add hw hgf hfc hgh hhc c,
    fun f g hg hf h1 => ?_⟩
  · have hx' : euclideanNorm (x - 0) < r := hx
    show euclideanNorm (x - 0) < ⌈r⌉₊ + 1
    linarith [Nat.le_ceil r]
  · calc |mollifiedEval W f| ≤ M 0 * (wAlphaOneNorm α g).toReal :=
          abs_mollifiedEval_le hw hg (by simpa using hf)
      _ ≤ M 0 * 1 := mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])) hM0
      _ = M 0 := mul_one _

end BallBounds

end QSH.WhiteNoise
