import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneGagliardo
import QuantitativeStochasticHomogenization.Ch05.Sec02.Lemma516
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Increment
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore

/-!
# Proposition 5.14 on `W^{α,1}` tests: the `L²` control

e1 `whiteNoise_ballMajorants_osBound` (sibling of `whiteNoise_ballMajorants`, adds
`M_R ≤ O₂(θ_R)`); e2 `integral_eval_sq`; e3 `lintegral_sq_le_of_ballMajorant`, with
`K_R = E[(M_R)₊²]`; e4 `memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub`: the mollified tests are
Cauchy in `L²` by e3 and converge to `f` a.e., so `f ∈ L²` by Fatou (Filled gap, on e4).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **`E[W(g)²] = ‖g‖²_{L²}`** for a smooth test `g`, under white-noise first marginal. -/
theorem integral_eval_sq {P : Measure (NoiseSample d × (ℕ → ℝ))}
    (hP : IsWhiteNoiseLaw (P.map Prod.fst)) (g : NoiseTest d) :
    ∫ w, (w.1 g) ^ 2 ∂P = ∫ y, g y ^ 2 := by
  have hm := measurable_noiseSample_eval g
  have := hP.1
  calc ∫ w, (w.1 g) ^ 2 ∂P = ∫ W, (W g) ^ 2 ∂(P.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable (hm.pow_const 2).aestronglyMeasurable).symm
    _ = ∫ x, x ^ 2 ∂((P.map Prod.fst).map fun W : NoiseSample d => W g) :=
        (integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    _ = _ := by
        rw [map_eval_eq_gaussianReal hP g,
          ← variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal,
          variance_fun_id_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]

theorem IsWAlphaOne.integrable {α : ℝ} {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hg : IsWAlphaOne α f g) : Integrable f :=
  hg.isWkp.nil ▸ hg.isWkp.integrable (l := []) (Nat.zero_le _)

theorem wAlphaOneNorm_ne_top {α : ℝ} {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hg : IsWAlphaOne α f g) : wAlphaOneNorm α g ≠ ⊤ := by
  have hk : wkpNorm univ 1 ⌊α⌋₊ g ≠ ⊤ := ENNReal.sum_ne_top.2 fun j hj =>
    ENNReal.sum_ne_top.2 fun w _ => (hg.isWkp.memLp _ (by
      rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).ne
  unfold wAlphaOneNorm fractionalSobolevNormOn
  split_ifs with h
  · exact hk
  · have hfrac : IsWkαp univ 1 ⌊α⌋₊ (α - ⌊α⌋₊) f g := by
      simpa only [IsWAlphaOne, h, ↓reduceIte] using hg
    exact ENNReal.add_ne_top.2 ⟨hk, ENNReal.sum_ne_top.2 fun w _ => (hfrac.2 w).ne⟩

/-- `‖φ‖_{W^{α,1}} < ∞` for a smooth test, in every dimension. -/
theorem smoothSobolevOneNorm_ne_top_of_wAlphaOne (α : ℝ≥0) (φ : NoiseTest d) :
    smoothSobolevOneNorm α φ ≠ ⊤ :=
  ne_top_of_le_ne_top (wAlphaOneNorm_ne_top (isWAlphaOne_listDerivative α φ))
    (smoothSobolevOneNorm_le_wAlphaOneNorm α φ)

/-- **The ball bounds are homogeneous**: if `|W ψ| ≤ M` for the tests `ψ` in `B_r` with
`‖ψ‖_{W^{α,1}} ≤ 1`, then `0 ≤ M` and `|W ψ| ≤ M ‖ψ‖_{W^{α,1}}` for every test `ψ` in `B_r`. -/
theorem abs_eval_le_of_ballBound {α : ℝ≥0} {W : NoiseSample d} {M r : ℝ}
    (hW : ∀ ψ : NoiseTest d, tsupport (ψ : Vec d → ℝ) ⊆ ball 0 r →
      smoothSobolevOneNorm α ψ ≤ 1 → |W ψ| ≤ M)
    {ψ : NoiseTest d} (hψ : tsupport (ψ : Vec d → ℝ) ⊆ ball 0 r) :
    0 ≤ M ∧ |W ψ| ≤ M * (smoothSobolevOneNorm α ψ).toReal ∧
      ENNReal.ofReal |W ψ| ≤ ENNReal.ofReal M * smoothSobolevOneNorm α ψ := by
  have hs : ∀ c : ℝ, tsupport ((c • ψ : NoiseTest d) : Vec d → ℝ) ⊆ ball 0 r := fun c => by
    rw [FunLike.coe_smul]
    exact (tsupport_smul_subset_right (fun _ => c) ψ).trans hψ
  have hM : 0 ≤ M := by
    simpa using hW _ (hs 0) (by rw [smoothSobolevOneNorm_smul]; simp)
  have hfin := smoothSobolevOneNorm_ne_top_of_wAlphaOne α ψ
  set N := (smoothSobolevOneNorm α ψ).toReal
  have key : ∀ t, N < t → |W ψ| ≤ M * t := fun t ht => by
    have ht0 : 0 < t := lt_of_le_of_lt ENNReal.toReal_nonneg ht
    have hn : smoothSobolevOneNorm α (t⁻¹ • ψ) ≤ 1 := by
      rw [smoothSobolevOneNorm_smul, Real.enorm_eq_ofReal_abs, abs_inv, abs_of_pos ht0,
        ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [inv_mul_le_iff₀ ht0, mul_one]; exact ht.le)
    have h1 := hW _ (hs _) hn
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht0, inv_mul_le_iff₀ ht0] at h1
    linarith
  have h : |W ψ| ≤ M * N := ge_of_tendsto (x := 𝓝[>] N)
    ((by fun_prop : Continuous fun t : ℝ => M * t).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi N) => key t ht)
  exact ⟨hM, h, (ENNReal.ofReal_le_ofReal h).trans_eq
    (by rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal hfin])⟩

/-- **`‖g‖²_{L²} ≤ K ‖g‖²_{W^{α,1}}` for smooth `g` supported in `B_{R+1}`**, `K = E[(M_R)₊²]`:
`|W(g)| ≤ M_R ‖g‖_{W^{α,1}}` (`abs_eval_le_of_ballBound`) and `E[W(g)²] = ‖g‖²_{L²}`. -/
theorem lintegral_sq_le_of_ballMajorant {α : ℝ≥0}
    {P : Measure (NoiseSample d × (ℕ → ℝ))} (hP : IsWhiteNoiseLaw (P.map Prod.fst)) {R : ℕ}
    {θ : ℝ} (hos : OsBound P (fun w => w.2 R) 2 θ)
    (hM : ∀ᵐ w ∂P, ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm α f ≤ 1 → |w.1 f| ≤ w.2 R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ φ : NoiseTest d, tsupport (φ : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      ∫⁻ x, ‖φ x‖ₑ ^ 2 ≤ K * smoothSobolevOneNorm α φ ^ 2 := by
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hP.1
  set X : NoiseSample d × (ℕ → ℝ) → ℝ := fun w => max (w.2 R) 0 with hX
  have hosX : OsBound P X 2 θ :=
    ⟨((measurable_pi_apply R).comp measurable_snd).max measurable_const, hos.2.1, hos.2.2.1,
      (lintegral_congr fun w => by
        rw [hX]; dsimp only; rw [max_eq_left (le_max_right (w.2 R) 0)]).trans_le hos.2.2.2⟩
  obtain ⟨hXi, -⟩ := hosX.integral_sq_le fun w => le_max_right _ _
  refine ⟨ENNReal.ofReal (∫ w, X w ^ 2 ∂P), ENNReal.ofReal_ne_top, fun φ hφ => ?_⟩
  set N := (smoothSobolevOneNorm α φ).toReal
  have hb : ∀ᵐ w ∂P, (w.1 φ) ^ 2 ≤ N ^ 2 * X w ^ 2 := by
    filter_upwards [hM] with w hw
    have h1 : |w.1 φ| ≤ X w * N := (abs_eval_le_of_ballBound hw hφ).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
    calc (w.1 φ) ^ 2 = |w.1 φ| ^ 2 := (sq_abs _).symm
      _ ≤ (X w * N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = N ^ 2 * X w ^ 2 := by ring
  have hφ2 : ∫ y, φ y ^ 2 ≤ N ^ 2 * ∫ w, X w ^ 2 ∂P := by
    rw [← integral_eval_sq hP φ, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hXi.const_mul _) hb
  have hint : Integrable (fun y => φ y ^ 2) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).integrable_sq
  calc ∫⁻ x, ‖φ x‖ₑ ^ 2 = ENNReal.ofReal (∫ y, φ y ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ ENNReal.ofReal (N ^ 2 * ∫ w, X w ^ 2 ∂P) := ENNReal.ofReal_le_ofReal hφ2
    _ = _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (smoothSobolevOneNorm_ne_top_of_wAlphaOne α φ)]

theorem fractionalSeminormOn_sub_le {σ : ℝ} {u v : Vec d → ℝ} (hu : AEMeasurable u)
    (hv : AEMeasurable v) :
    fractionalSeminormOn σ 1 univ (fun x => u x - v x) ≤
      fractionalSeminormOn σ 1 univ u + fractionalSeminormOn σ 1 univ v := by
  rw [fractionalSeminormOn_univ_one_eq (v := fun x => u x - v x) (hu.sub hv),
    fractionalSeminormOn_univ_one_eq hu, fractionalSeminormOn_univ_one_eq hv, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((congrArg (eLpNorm · 1 volume) ?_).trans_le
    (eLpNorm_sub_le le_rfl)) bot_le
  funext q
  simp only [gagliardoQuotientOne, Pi.sub_apply]
  ring

private theorem wkpNorm_sub_le {k : ℕ} (a b : List (Fin d) → Vec d → ℝ) :
    wkpNorm univ 1 k (fun l x => a l x - b l x) ≤ wkpNorm univ 1 k a + wkpNorm univ 1 k b := by
  unfold wkpNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ => eLpNorm_sub_le le_rfl

theorem wAlphaOneNorm_sub_le {α : ℝ} {a b : List (Fin d) → Vec d → ℝ}
    (ha : ∀ l : List (Fin d), l.length ≤ ⌊α⌋₊ → AEStronglyMeasurable (a l))
    (hb : ∀ l : List (Fin d), l.length ≤ ⌊α⌋₊ → AEStronglyMeasurable (b l)) :
    wAlphaOneNorm α (fun l x => a l x - b l x) ≤ wAlphaOneNorm α a + wAlphaOneNorm α b := by
  unfold wAlphaOneNorm fractionalSobolevNormOn
  split_ifs
  · exact wkpNorm_sub_le a b
  · refine (add_le_add (wkpNorm_sub_le a b) (Finset.sum_le_sum fun w _ =>
      fractionalSeminormOn_sub_le (ha _ List.length_ofFn.le).aemeasurable
        (hb _ List.length_ofFn.le).aemeasurable)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    ring

theorem listDerivative_sub (φ ψ : NoiseTest d) (l : List (Fin d)) :
    listDerivative l ((φ - ψ : NoiseTest d) : Vec d → ℝ) =
      fun x => listDerivative l φ x - listDerivative l ψ x := by
  change l.foldr coordinateDerivative (fun y => φ y - ψ y) = _
  exact foldr_coordinateDerivative_sub l φ.contDiff ψ.contDiff

/-- `‖ζ_ε ∗ f - ζ_{ε'} ∗ f‖_{W^{α,1}} ≤ ‖ζ_ε ∗ g - g‖_{W^{α,1}} + ‖ζ_{ε'} ∗ g - g‖_{W^{α,1}}`. -/
theorem wAlphaOneNorm_mollifiedTest_sub_le {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') {α : ℝ}
    {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g)
    (hfc : HasCompactSupport f) :
    wAlphaOneNorm α (fun l => listDerivative l (mollifiedTest ε f - mollifiedTest ε' f)) ≤
      wAlphaOneNorm α (fun l x => mollifierConv ε (g l) x - g l x) +
        wAlphaOneNorm α (fun l x => mollifierConv ε' (g l) x - g l x) := by
  have hk := hg.isWkp
  have hm : ∀ δ, 0 < δ → ∀ l : List (Fin d), l.length ≤ ⌊α⌋₊ →
      AEStronglyMeasurable (fun x => mollifierConv δ (g l) x - g l x) := fun δ hδ l hl =>
    (contDiff_mollifierConv hδ (hk.integrable hl).locallyIntegrable).continuous
      |>.aestronglyMeasurable.sub (hk.integrable hl).aestronglyMeasurable
  rw [wAlphaOneNorm_congr (g' := fun l x => (mollifierConv ε (g l) x - g l x) -
    (mollifierConv ε' (g l) x - g l x)) fun l hl => ?_]
  · exact wAlphaOneNorm_sub_le (hm ε hε) (hm ε' hε')
  rw [listDerivative_sub, listDerivative_mollifiedTest hε hg hfc hl,
    listDerivative_mollifiedTest hε' hg hfc hl]
  funext x
  ring

theorem exists_tsupport_subset_ball_nat {f : Vec d → ℝ} (hfc : HasCompactSupport f) :
    ∃ R : ℕ, tsupport f ⊆ ball 0 (R + 1) := by
  obtain ⟨C, hC⟩ := hfc.isCompact.exists_bound_of_continuousOn
    mollifier_continuous_euclideanNorm.continuousOn
  refine ⟨⌈C⌉₊, fun x hx => ?_⟩
  show euclideanNorm (x - 0) < ⌈C⌉₊ + 1
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  rw [sub_zero]
  linarith [le_abs_self (euclideanNorm x), Nat.le_ceil C]

theorem eventually_tsupport_mollifiedTest_subset {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (hfc : HasCompactSupport f) {r : ℝ}
    (hfr : tsupport f ⊆ ball 0 r) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, tsupport (mollifiedTest (ε n) f : Vec d → ℝ) ⊆ ball 0 r := by
  obtain ⟨δ, hδ, hball⟩ := exists_tsupport_mollifierConv_subset_ball hfc hfr
  filter_upwards [hε0.eventually (gt_mem_nhds hδ)] with n hn
  rw [coe_mollifiedTest (hε n) hf hfc]
  exact hball _ (hε n) hn

/-- **The ball majorants in every dimension**: `whiteNoise_ballMajorants_osBound` for `d ≥ 1`;
for `d = 0`, `smoothUnitBallSobolevMajorant_zero` with `M_R = M` for every `R` (every test of
`ℝ⁰` lies in `B₁`), as in `whiteNoiseLocNegSobolev`. -/
theorem ballMajorants_law (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧ (∀ R, ∃ θ, OsBound P (fun w => w.2 R) 2 θ) ∧
        ∀ᵐ w ∂P, ∀ (R : ℕ) (f : NoiseTest d), tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
            smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
              |w.1 f| ≤ w.2 R := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨C, hC, P, hlaw, hos, hae⟩ := smoothUnitBallSobolevMajorant_zero α hα
    set Φ : NoiseSample 0 × ℝ → NoiseSample 0 × (ℕ → ℝ) := fun w => (w.1, fun _ => w.2)
    have hΦm : Measurable Φ := measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
    have hrange : MeasurableSet (range Φ) := by
      have : range Φ = ⋂ n : ℕ, {w | w.2 n = w.2 0} := Set.ext fun w =>
        ⟨fun ⟨u, hu⟩ => hu ▸ mem_iInter.2 fun n => rfl, fun hw =>
          ⟨(w.1, w.2 0), Prod.ext rfl (funext fun n => (mem_iInter.1 hw n).symm)⟩⟩
      exact this ▸ MeasurableSet.iInter fun n => measurableSet_eq_fun
        ((measurable_pi_apply n).comp measurable_snd) ((measurable_pi_apply 0).comp measurable_snd)
    have hΦ : MeasurableEmbedding Φ := MeasurableEmbedding.of_measurable_inverse hΦm hrange
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) fun w => rfl
    have hos' : ∀ R, OsBound (P.map Φ) (fun w => w.2 R) 2 C := fun R =>
      OsBound.map_of_comp hΦm ((measurable_pi_apply R).comp measurable_snd) hos
    refine ⟨C, hC, P.map Φ, by rw [Measure.map_map measurable_fst hΦm]; exact hlaw, hos' 0,
      fun R => ⟨C, hos' R⟩, ?_⟩
    rw [hΦ.ae_map_iff]
    filter_upwards [hae] with w hw R f _ hfn
    exact hw f (fun x _ => by simp [ball, euclideanNorm, euclideanSq, dot]) hfn
  · obtain ⟨C, hC, P, h1, h2, h3, h4⟩ := whiteNoise_ballMajorants_osBound hd α hα
    exact ⟨C, hC, P, h1, h2, h3, h4⟩

/-- **`W^{α,1}(ℝ^d)` with compact support is in `L²` for `α > d/2`, and the mollified tests
converge in `L²`**: `f ∈ L²` and `‖ζ_{ε_n} ∗ f - f‖_{L²} → 0`.

Filled gap (Proposition 5.14: the printed variance ‖f‖²_{L²} needs f ∈ L² for f ∈ W^{α,1}(ℝ^d)
with compact support, α > d/2, not shown in the print. Here, for smooth g in B_{R+1},
‖g‖²_{L²} = E[W(g)²] ≤ E[M_R²]·‖g‖²_{W^{α,1}} by the white-noise law and the ball majorants, and
f ∈ L² follows by mollification.) -/
theorem memLp_two_and_tendsto_eLpNorm_mollifiedTest_sub {α : ℝ}
    (hα : (d : ℝ) / 2 < α) {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hg : IsWAlphaOne α f g) (hfc : HasCompactSupport f) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    MemLp f 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => mollifiedTest (ε n) f x - f x) 2 volume) atTop
        (𝓝 0) := by
  obtain ⟨-, -, P, hP, -, hosR, hM⟩ := ballMajorants_law α hα
  have hfi := hg.integrable
  obtain ⟨R, hfR⟩ := exists_tsupport_subset_ball_nat hfc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_tsupport_mollifiedTest_subset hfi.locallyIntegrable hfc hfR hε hε0)
  obtain ⟨θ, hos⟩ := hosR R
  obtain ⟨K, hK, hKb⟩ := lintegral_sq_le_of_ballMajorant hP hos (hM.mono fun w hw => hw R)
  set D : ℕ → ℝ≥0∞ := fun n => wAlphaOneNorm α (fun l x => mollifierConv (ε n) (g l) x - g l x)
  have hD : Tendsto D atTop (𝓝 0) := tendsto_wAlphaOneNorm_mollifierConv_sub hg hε hε0
  have hpair : ∀ n m, N₀ ≤ n → N₀ ≤ m →
      ∫⁻ x, ‖mollifiedTest (ε n) f x - mollifiedTest (ε m) f x‖ₑ ^ 2 ≤ K * (D n + D m) ^ 2 := by
    intro n m hn hm
    set φ : NoiseTest d := mollifiedTest (ε n) f - mollifiedTest (ε m) f
    have hφs : tsupport (φ : Vec d → ℝ) ⊆ ball 0 (R + 1) := fun x hx =>
      ((closure_mono (Function.support_sub _ _)).trans closure_union.subset hx).elim
        (fun h => hN₀ n hn h) (fun h => hN₀ m hm h)
    calc ∫⁻ x, ‖mollifiedTest (ε n) f x - mollifiedTest (ε m) f x‖ₑ ^ 2
        = ∫⁻ x, ‖φ x‖ₑ ^ 2 := rfl
      _ ≤ K * smoothSobolevOneNorm ⟨α, _⟩ φ ^ 2 := hKb φ hφs
      _ ≤ K * (D n + D m) ^ 2 := by
          gcongr
          exact (smoothSobolevOneNorm_le_wAlphaOneNorm _ φ).trans
            (wAlphaOneNorm_mollifiedTest_sub_le (hε n) (hε m) hg hfc)
  have hae : ∀ᵐ x, Tendsto (fun m => mollifiedTest (ε m) f x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_tendsto_mollifierConv hfi.locallyIntegrable hε hε0] with x hx
    refine hx.congr fun m => ?_
    rw [coe_mollifiedTest (hε m) hfi.locallyIntegrable hfc]
  have hbound : ∀ n, N₀ ≤ n → ∫⁻ x, ‖mollifiedTest (ε n) f x - f x‖ₑ ^ 2 ≤ K * D n ^ 2 := by
    intro n hn
    calc ∫⁻ x, ‖mollifiedTest (ε n) f x - f x‖ₑ ^ 2
        = ∫⁻ x, liminf (fun m => ‖mollifiedTest (ε n) f x - mollifiedTest (ε m) f x‖ₑ ^ 2)
            atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          exact (ENNReal.Tendsto.pow (tendsto_const_nhds.sub hx).enorm).liminf_eq.symm
      _ ≤ liminf (fun m => ∫⁻ x, ‖mollifiedTest (ε n) f x - mollifiedTest (ε m) f x‖ₑ ^ 2)
            atTop := lintegral_liminf_le' fun m =>
          (((mollifiedTest (ε n) f).contDiff.continuous.sub
            (mollifiedTest (ε m) f).contDiff.continuous).measurable.enorm.pow_const 2).aemeasurable
      _ ≤ liminf (fun m => K * (D n + D m) ^ 2) atTop :=
          liminf_le_liminf (by
            filter_upwards [eventually_ge_atTop N₀] with m hm; exact hpair n m hn hm)
      _ = K * D n ^ 2 := by
          rw [(ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) (tendsto_const_nhds.add hD))
            (Or.inr hK)).liminf_eq, add_zero]
  have hKD : Tendsto (fun n => K * D n ^ 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) hD) (Or.inr hK)
  have hlint : Tendsto (fun n => ∫⁻ x, ‖mollifiedTest (ε n) f x - f x‖ₑ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKD
      (.of_forall fun _ => bot_le) ((eventually_ge_atTop N₀).mono hbound)
  have hdm : ∀ n, AEStronglyMeasurable (fun x => mollifiedTest (ε n) f x - f x) := fun n =>
    (mollifiedTest (ε n) f).contDiff.continuous.aestronglyMeasurable.sub hfi.aestronglyMeasurable
  have hL2 : Tendsto (fun n => eLpNorm (fun x => mollifiedTest (ε n) f x - f x) 2 volume) atTop
      (𝓝 0) := by
    have hc := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hlint
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
    refine hc.congr fun n => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hdm n)]
    simp
  refine ⟨?_, hL2⟩
  obtain ⟨n, hn⟩ := (hL2.eventually (gt_mem_nhds zero_lt_one)).exists
  have h2 : MemLp (fun x => mollifiedTest (ε n) f x - f x) 2 volume := hn.trans ENNReal.one_lt_top
  exact (((mollifiedTest (ε n) f).contDiff.continuous.memLp_of_hasCompactSupport
    (mollifiedTest (ε n) f).hasCompactSupport).sub h2).ae_eq (.of_forall fun _ => sub_sub_cancel ..)

end QSH.WhiteNoise
