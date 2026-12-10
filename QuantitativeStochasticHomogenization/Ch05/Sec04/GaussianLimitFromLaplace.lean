import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real
import QuantitativeStochasticHomogenization.Ch05.Sec01.Lemma52
import QuantitativeStochasticHomogenization.Ch05.Sec04.NearGaussianAlgebra

/-!
# Section 5.4: Laplace transforms converging to a parabola give a Gaussian limit in law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.4, proof of Proposition 5.25, the step after (5.106): "this statement implies that, for
any given bounded interval, the Laplace transform of the random variable on the left-hand side of
(5.106) converges to a parabola as `r` tends to infinity; and this suffices to prove the desired
convergence in law"; and Section 5.1, Remark 5.3, for the joint convergence.

* `tendsto_gaussianReal_of_tendsto_integral_exp` and
  `tendstoInDistribution_gaussianReal_of_tendsto_integral_exp`: if `E[exp(λ X_i)] → exp(σ²λ²/2)`
  for every `λ ∈ ℝ`, then `X_i → N(0, σ²)` in law. The laws are tight by the exponential moments
  at `λ = ±1`, so their closure is compact (Prokhorov); at a limit point the truncations
  `min(exp(λx), M)` pass to the limit and the exponential moment at `2λ` controls the truncation
  error, so every limit point has the Laplace transform `exp(σ²λ²/2)` of `N(0, σ²)`, and the
  Laplace transform determines the law.
* `tendstoInDistribution_gaussianReal_of_isNearGaussian`: the form (5.106) takes in the proof of
  Proposition 5.25 and in Remark 5.31. If for every `λ₂ < ∞` and `c > 0` there is `σ(λ₂, c)` with
  `X_i = N(σ(λ₂, c)², λ₂, c)` eventually, then the variances `σ(λ₂, c)²` form a Cauchy family as
  `c → 0` (`IsNearGaussian.abs_sub_variance_le`); their limit `σ²` satisfies `X_i = N(σ², λ₂, c)`
  eventually for every `λ₂` and `c > 0`, and `X_i → N(0, σ²)` in law.
* `remark_5_3`: if `λ·X_i` converges in law for every `λ ∈ ℝ^d`, then `X_i` converges in law; the
  laws are tight since each `λ·X_i` is, and any two limit points coincide by Lemma 5.2 (2).
* `tendstoInDistribution_of_forall_isNearGaussian_dot`: the joint form used for Proposition 5.25:
  if every linear combination `λ·X_i` satisfies (5.106), then `X_i` converges in law to a random
  vector whose linear combinations `λ·X` are centered Gaussians.

The filter `l` is arbitrary in the first two statements and nontrivial in the form (5.106); the
vector statements take a nontrivial countably generated filter (such as `atTop` on `ℝ`), through
sequences.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction

noncomputable section

namespace QSH

/-- The law `μ.map id` is `μ`, as probability measures. -/
private lemma mk_map_id {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    (⟨μ.map id, inferInstance⟩ : ProbabilityMeasure E) = ⟨μ, inferInstance⟩ :=
  ProbabilityMeasure.toMeasure_injective Measure.map_id

private lemma mk_map_id_eq {E : Type*} [MeasurableSpace E] (ρ : ProbabilityMeasure E) :
    (⟨(ρ : Measure E).map id, inferInstance⟩ : ProbabilityMeasure E) = ρ :=
  ProbabilityMeasure.toMeasure_injective Measure.map_id

section Scalar

variable {ι : Type*} {l : Filter ι}

/-- Tail bound from the exponential moments at `λ = ±1`:
`ρ(|x| > r) ≤ 2B e^{-r}` when `E[e^{±x}] ≤ B`. -/
private lemma measure_norm_gt_le_of_integral_exp {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {B : ℝ} (h1 : Integrable (fun x => Real.exp (1 * x)) ρ)
    (h2 : Integrable (fun x => Real.exp (-1 * x)) ρ) (hB1 : ∫ x, Real.exp (1 * x) ∂ρ ≤ B)
    (hB2 : ∫ x, Real.exp (-1 * x) ∂ρ ≤ B) (r : ℝ) :
    ρ {x | r < ‖x‖} ≤ ENNReal.ofReal (2 * B * Real.exp (-r)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => Real.exp (1 * x) + Real.exp (-1 * x) := ⟨_, rfl⟩
  have hf0 : 0 ≤ᵐ[ρ] f := ae_of_all _ fun x => by rw [hf]; positivity
  have hfi : Integrable f ρ := by rw [hf]; exact h1.add h2
  have hM := mul_meas_ge_le_integral_of_nonneg hf0 hfi (Real.exp r)
  have hsub : {x : ℝ | r < ‖x‖} ⊆ {x | Real.exp r ≤ f x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
    rw [hf]
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      have : Real.exp r ≤ Real.exp (1 * x) := Real.exp_le_exp.2 (by linarith)
      have := Real.exp_pos (-1 * x)
      linarith
    · rw [abs_of_neg h] at hx
      have : Real.exp r ≤ Real.exp (-1 * x) := Real.exp_le_exp.2 (by linarith)
      have := Real.exp_pos (1 * x)
      linarith
  have hint : ∫ x, f x ∂ρ ≤ 2 * B := by
    rw [hf, integral_add h1 h2]
    linarith
  have hreal : ρ.real {x | Real.exp r ≤ f x} ≤ 2 * B * Real.exp (-r) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos r), mul_comm]
    linarith
  calc ρ {x | r < ‖x‖} ≤ ρ {x | Real.exp r ≤ f x} := measure_mono hsub
    _ = ENNReal.ofReal (ρ.real {x | Real.exp r ≤ f x}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (2 * B * Real.exp (-r)) := ENNReal.ofReal_le_ofReal hreal

/-- The truncation `x ↦ min(exp(t x), M)`, a bounded continuous function for `M ≥ 0`. -/
private def truncExp (t M : ℝ) (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (Real.exp (t * x)) M, by fun_prop⟩ M
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := min_le_right (Real.exp (t * x)) M
      have h2 := min_le_right (Real.exp (t * y)) M
      have h3 : 0 ≤ min (Real.exp (t * x)) M := le_min (Real.exp_pos _).le hM
      have h4 : 0 ≤ min (Real.exp (t * y)) M := le_min (Real.exp_pos _).le hM
      rw [abs_le]
      constructor <;> linarith)

private lemma truncExp_apply (t M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    truncExp t M hM x = min (Real.exp (t * x)) M := rfl

/-- The truncation error: `e - min(e, M) ≤ e² / M`. -/
private lemma sub_min_le_sq_div {e M : ℝ} (hM : 0 < M) (he : 0 ≤ e) :
    e - min e M ≤ e ^ 2 / M := by
  rcases le_total e M with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h, le_div_iff₀ hM]
    nlinarith

/-- **Identification of a limit point by its Laplace transform**: if `μ_i → ρ` along a nontrivial
filter and `E_{μ_i}[exp(t x)] → exp(v t²/2)` for every `t`, then `exp(t x)` is `ρ`-integrable and
`E_ρ[exp(t x)] = exp(v t²/2)`. -/
private lemma integral_exp_eq_of_tendsto {F : Filter ι} [F.NeBot] {μ : ι → ProbabilityMeasure ℝ}
    {ρ : ProbabilityMeasure ℝ} (hF : Tendsto μ F (𝓝 ρ)) (v : ℝ)
    (hint : ∀ t : ℝ, ∀ᶠ i in F, Integrable (fun x => Real.exp (t * x)) (μ i))
    (hlim : ∀ t : ℝ, Tendsto (fun i => ∫ x, Real.exp (t * x) ∂(μ i)) F
      (𝓝 (Real.exp (v * t ^ 2 / 2)))) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (ρ : Measure ℝ) ∧
      ∫ x, Real.exp (t * x) ∂(ρ : Measure ℝ) = Real.exp (v * t ^ 2 / 2) := by
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (v * t ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (v * (2 * t) ^ 2 / 2) + 1 := ⟨_, rfl⟩
  have hlimt : Tendsto (fun i => ∫ x, Real.exp (t * x) ∂(μ i)) F (𝓝 G) := by
    rw [hG]
    exact hlim t
  rw [← hG]
  have hev : ∀ᶠ i in F, Integrable (fun x => Real.exp (t * x)) (μ i) ∧
      Integrable (fun x => Real.exp (2 * t * x)) (μ i) ∧
        ∫ x, Real.exp (2 * t * x) ∂(μ i) ≤ C :=
    (hint t).and ((hint (2 * t)).and ((hlim (2 * t)).eventually (Iic_mem_nhds (by
      rw [hC]; linarith))))
  have hM : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  -- the truncations `f n = min(exp(t x), n + 1)` and their integrals `A n` under `ρ`
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ →ᵇ ℝ, f = fun n : ℕ => truncExp t ((n : ℝ) + 1) (hM n).le :=
    ⟨_, rfl⟩
  have hfx : ∀ (n : ℕ) (x : ℝ), f n x = min (Real.exp (t * x)) ((n : ℝ) + 1) := fun n x => by
    rw [hf, truncExp_apply]
  have hA : ∀ n : ℕ, Tendsto (fun i => ∫ x, f n x ∂(μ i)) F (𝓝 (∫ x, f n x ∂(ρ : Measure ℝ))) :=
    fun n => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hF (f n)
  have hup : ∀ n : ℕ, ∫ x, f n x ∂(ρ : Measure ℝ) ≤ G := fun n =>
    le_of_tendsto_of_tendsto (hA n) hlimt (hev.mono fun i hi =>
      integral_mono ((f n).integrable _) hi.1 fun x => by rw [hfx]; exact min_le_left _ _)
  have hlow : ∀ n : ℕ, G - C * (1 / ((n : ℝ) + 1)) ≤ ∫ x, f n x ∂(ρ : Measure ℝ) := fun n =>
    le_of_tendsto_of_tendsto (hlimt.sub_const _) (hA n) (hev.mono fun i hi => by
      have hd : ∫ x, Real.exp (t * x) ∂(μ i) - ∫ x, f n x ∂(μ i) ≤ C * (1 / ((n : ℝ) + 1)) := by
        rw [← integral_sub hi.1 ((f n).integrable _)]
        calc ∫ x, (Real.exp (t * x) - f n x) ∂(μ i)
            ≤ ∫ x, Real.exp (2 * t * x) / ((n : ℝ) + 1) ∂(μ i) := by
              refine integral_mono (hi.1.sub ((f n).integrable _)) (hi.2.1.div_const _)
                fun x => ?_
              have e : Real.exp (2 * t * x) = Real.exp (t * x) ^ 2 := by
                rw [sq, ← Real.exp_add]
                ring_nf
              show Real.exp (t * x) - f n x ≤ Real.exp (2 * t * x) / ((n : ℝ) + 1)
              rw [hfx, e]
              exact sub_min_le_sq_div (hM n) (Real.exp_pos _).le
          _ = (∫ x, Real.exp (2 * t * x) ∂(μ i)) / ((n : ℝ) + 1) := integral_div _ _
          _ ≤ C / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hi.2.2 (hM n).le
          _ = C * (1 / ((n : ℝ) + 1)) := by ring
      show ∫ x, Real.exp (t * x) ∂(μ i) - C * (1 / ((n : ℝ) + 1)) ≤ ∫ x, f n x ∂(μ i)
      linarith)
  -- monotone convergence of the truncations
  have hmono : ∀ x : ℝ, Monotone fun n : ℕ => f n x := fun x n m hnm => by
    simp only [hfx]
    exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hpt : ∀ x : ℝ, Tendsto (fun n : ℕ => f n x) atTop (𝓝 (Real.exp (t * x))) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (t * x))
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    show Real.exp (t * x) = f n x
    rw [hfx, min_eq_left]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ρ : Measure ℝ) ≤ ENNReal.ofReal G := by
    have hT := lintegral_tendsto_of_tendsto_of_monotone (μ := (ρ : Measure ℝ))
      (f := fun n x => ENNReal.ofReal (f n x)) (F := fun x => ENNReal.ofReal (Real.exp (t * x)))
      (fun n => ((f n).continuous.measurable.ennreal_ofReal).aemeasurable)
      (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal (hmono x hnm))
      (ae_of_all _ fun x => (ENNReal.continuous_ofReal.tendsto _).comp (hpt x))
    refine le_of_tendsto' hT fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable _)
      (ae_of_all _ fun x => by rw [hfx]; exact le_min (Real.exp_pos _).le (hM n).le)]
    exact ENNReal.ofReal_le_ofReal (hup n)
  have hI : Integrable (fun x => Real.exp (t * x)) (ρ : Measure ℝ) :=
    ⟨(by fun_prop : Continuous fun x : ℝ => Real.exp (t * x)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)).2
        (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hDC : Tendsto (fun n => ∫ x, f n x ∂(ρ : Measure ℝ)) atTop
      (𝓝 (∫ x, Real.exp (t * x) ∂(ρ : Measure ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun x => Real.exp (t * x))
      (fun n => (f n).continuous.aestronglyMeasurable) hI
      (fun n => ae_of_all _ fun x => by
        rw [hfx, Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le (hM n).le)]
        exact min_le_left _ _)
      (ae_of_all _ hpt)
  refine ⟨hI, le_antisymm (le_of_tendsto' hDC hup) ?_⟩
  have hC0 : Tendsto (fun n : ℕ => G - C * (1 / ((n : ℝ) + 1))) atTop (𝓝 G) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)
  exact le_of_tendsto_of_tendsto' hC0 hDC hlow

/-- **Laplace transforms converging to a parabola give convergence in law** (measure form): if
`E_{μ_i}[exp(t x)] → exp(v t²/2)` for every `t ∈ ℝ`, then `μ_i → N(0, v)` weakly. -/
theorem tendsto_gaussianReal_of_tendsto_integral_exp {μ : ι → ProbabilityMeasure ℝ} (v : ℝ≥0)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x => Real.exp (t * x)) (μ i))
    (hlim : ∀ t : ℝ, Tendsto (fun i => ∫ x, Real.exp (t * x) ∂(μ i)) l
      (𝓝 (Real.exp (v * t ^ 2 / 2)))) :
    Tendsto μ l (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp ((v : ℝ) / 2) + 1 := ⟨_, rfl⟩
  have hB1 : Real.exp ((v : ℝ) * 1 ^ 2 / 2) < B := by rw [hB, one_pow, mul_one]; linarith
  have hB2 : Real.exp ((v : ℝ) * (-1) ^ 2 / 2) < B := by rw [hB, neg_one_sq, mul_one]; linarith
  obtain ⟨s, hs⟩ : ∃ s : Set ι, s = {i | Integrable (fun x => Real.exp (1 * x)) (μ i) ∧
      Integrable (fun x => Real.exp (-1 * x)) (μ i) ∧ ∫ x, Real.exp (1 * x) ∂(μ i) ≤ B ∧
        ∫ x, Real.exp (-1 * x) ∂(μ i) ≤ B} := ⟨_, rfl⟩
  have hsl : s ∈ l := by
    rw [hs]
    exact (hint 1).and ((hint (-1)).and (((hlim 1).eventually (Iic_mem_nhds hB1)).and
      ((hlim (-1)).eventually (Iic_mem_nhds hB2))))
  have hT : IsTightMeasureSet {(ρ : Measure ℝ) | ρ ∈ μ '' s} := by
    apply isTightMeasureSet_of_tendsto_measure_norm_gt
    have hup : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * B * Real.exp (-r))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => 2 * B * Real.exp (-r)) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * B)
      simpa using ENNReal.tendsto_ofReal h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => zero_le) fun r => iSup₂_le fun ρ hρ => ?_
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hρ
    rw [hs] at hi
    exact measure_norm_gt_le_of_integral_exp hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 r
  have hK := isCompact_closure_of_isTightMeasureSet hT
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset hsl fun i hi => subset_closure ⟨i, hi, rfl⟩) fun ρ _ hρ => ?_
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hρ
  have key := integral_exp_eq_of_tendsto hU v (fun t => (hint t).filter_mono hUl)
    (fun t => (hlim t).mono_left hUl)
  have hmgf : mgf id (ρ : Measure ℝ) = mgf id (gaussianReal 0 v) := by
    funext t
    rw [mgf_id_gaussianReal]
    simp only [mgf, id_eq]
    rw [(key t).2, zero_mul, zero_add]
  have hset : integrableExpSet id (ρ : Measure ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun t => (key t).1
  apply ProbabilityMeasure.toMeasure_injective
  show (ρ : Measure ℝ) = gaussianReal 0 v
  refine Measure.ext_of_complexMGF_id_eq (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf hmgf (by simp [hset])

variable {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → ℝ}

/-- **Laplace transforms converging to a parabola give convergence in law**: if
`E[exp(λ X_i)] → exp(σ²λ²/2)` for every `λ ∈ ℝ`, then `X_i → N(0, σ²)` in law. -/
theorem tendstoInDistribution_gaussianReal_of_tendsto_integral_exp
    (hX : ∀ i, AEMeasurable (X i) (P i)) (v : ℝ≥0)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun ω => Real.exp (t * X i ω)) (P i))
    (hlim : ∀ t : ℝ, Tendsto (fun i => ∫ ω, Real.exp (t * X i ω) ∂(P i)) l
      (𝓝 (Real.exp (v * t ^ 2 / 2)))) :
    TendstoInDistribution X l id P (gaussianReal 0 v) where
  forall_aemeasurable := hX
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have hmap : ∀ i t, ∫ x, Real.exp (t * x) ∂((P i).map (X i)) =
        ∫ ω, Real.exp (t * X i ω) ∂(P i) := fun i t =>
      integral_map (hX i) (by fun_prop)
    have hint' : ∀ i t, Integrable (fun x => Real.exp (t * x)) ((P i).map (X i)) ↔
        Integrable (fun ω => Real.exp (t * X i ω)) (P i) := fun i t =>
      integrable_map_measure (by fun_prop) (hX i)
    have h := tendsto_gaussianReal_of_tendsto_integral_exp (l := l)
      (μ := fun i => ⟨(P i).map (X i), inferInstance⟩) v
      (fun t => (hint t).mono fun i hi => (hint' i t).2 hi)
      (fun t => by simpa only [ProbabilityMeasure.coe_mk, hmap] using hlim t)
    rw [mk_map_id]
    exact h

/-- **The form (5.106)**: if for every `λ₂` and `c > 0` there is `σ` with `X_i = N(σ², λ₂, c)`
eventually, then there is a single `σ` with `X_i = N(σ², λ₂, c)` eventually for every `λ₂` and
`c > 0` (the variances form a Cauchy family as `c → 0`), and `X_i → N(0, σ²)` in law. -/
theorem tendstoInDistribution_gaussianReal_of_isNearGaussian [l.NeBot]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : ∀ L c : ℝ, 0 < c → ∃ σ : ℝ, ∀ᶠ i in l, IsNearGaussian (P i) (X i) (σ ^ 2) L c) :
    ∃ σ : ℝ, (∀ L c : ℝ, 0 < c → ∀ᶠ i in l, IsNearGaussian (P i) (X i) (σ ^ 2) L c) ∧
      TendstoInDistribution X l id P (gaussianReal 0 (σ ^ 2).toNNReal) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose σs hσs using fun n : ℕ => h 1 (1 / ((n : ℝ) + 1)) (hpos n)
  have hclose : ∀ n m : ℕ, |σs n ^ 2 - σs m ^ 2| ≤ 2 * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) :=
    fun n m => by
      obtain ⟨i, hi⟩ := ((hσs n).and (hσs m)).exists
      exact hi.1.abs_sub_variance_le hi.2 one_pos
  have hanti : ∀ N n : ℕ, N ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun N n hn =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hb : Tendsto (fun N : ℕ => 4 * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  have hcs : CauchySeq fun n => σs n ^ 2 := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) hb
    rw [Real.dist_eq]
    have := hclose n m
    have := hanti N n hn
    have := hanti N m hm
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcs
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n => sq_nonneg _
  have hvclose : ∀ n : ℕ, |σs n ^ 2 - v| ≤ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    have hlim : Tendsto (fun m : ℕ => |σs n ^ 2 - σs m ^ 2|) atTop (𝓝 |σs n ^ 2 - v|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hv)
    have hlim' : Tendsto (fun m : ℕ => 2 * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1))) atTop
        (𝓝 (2 * (1 / ((n : ℝ) + 1)))) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul 2
    exact le_of_tendsto_of_tendsto' hlim hlim' fun m => hclose n m
  have hσv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
  have hall : ∀ L c : ℝ, 0 < c → ∀ᶠ i in l, IsNearGaussian (P i) (X i) (Real.sqrt v ^ 2) L c := by
    intro L c hc
    obtain ⟨σ', hσ'⟩ := h (max L 1) (c / 4) (by positivity)
    have hcomp : |σ' ^ 2 - v| ≤ c / 2 := by
      have hn : ∀ n : ℕ, |σ' ^ 2 - v| ≤ c / 2 + 4 * (1 / ((n : ℝ) + 1)) := fun n => by
        obtain ⟨i, hi⟩ := (hσ'.and (hσs n)).exists
        have h1 := (hi.1.mono (le_max_right L 1) le_rfl).abs_sub_variance_le hi.2 one_pos
        have h2 := hvclose n
        have h3 := abs_sub_le (σ' ^ 2) (σs n ^ 2) v
        linarith
      have hT : Tendsto (fun n : ℕ => c / 2 + 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (c / 2)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)
      exact ge_of_tendsto' hT hn
    refine hσ'.mono fun i hi => ?_
    have e : σ' ^ 2 = v + (σ' ^ 2 - v) := by ring
    rw [e] at hi
    rw [hσv]
    exact (hi.mono (le_max_left L 1) le_rfl).of_add_variance.mono le_rfl (by linarith)
  refine ⟨Real.sqrt v, hall, ?_⟩
  have hcoe : (((Real.sqrt v) ^ 2).toNNReal : ℝ) = v := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), hσv]
  refine tendstoInDistribution_gaussianReal_of_tendsto_integral_exp hX _ (fun t => ?_)
    (fun t => ?_)
  · exact (hall (|t| + 1) 1 one_pos).mono fun i hi =>
      (hi t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).1
  · rw [hcoe]
    have hev := fun c (hc : 0 < c) => (hall (|t| + 1) c hc).mono fun i hi =>
      hi t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hlog : Tendsto (fun i => Real.log (∫ ω, Real.exp (t * X i ω) ∂(P i))) l
        (𝓝 (v * t ^ 2 / 2)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hc : 0 < ε / (2 * (t ^ 2 + 1)) := by positivity
      refine (hev _ hc).mono fun i hi => ?_
      rw [Real.dist_eq]
      have hle : ε / (2 * (t ^ 2 + 1)) * t ^ 2 ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg t]
      rw [hσv] at hi
      linarith [hi.2]
    refine ((Real.continuous_exp.tendsto _).comp hlog).congr' ?_
    refine (hev 1 one_pos).mono fun i hi => ?_
    exact Real.exp_log (integral_exp_pos hi.1)

end Scalar

section Vector

variable {d : ℕ}

private lemma continuous_dot_vec (a : Vec d) : Continuous fun x : Vec d => dot a x :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Two probability laws on `ℝ^d` with the same laws of every `λ·X` coincide (Lemma 5.2 (2)). -/
private lemma eq_of_forall_map_dot_eq {ρ ρ' : ProbabilityMeasure (Vec d)}
    (h : ∀ a : Vec d, ρ.map (fun x => dot a x) =
      ρ'.map (fun x => dot a x)) : ρ = ρ' := by
  apply ProbabilityMeasure.toMeasure_injective
  have := lemma_5_2_map_eq (P₁ := (ρ : Measure (Vec d))) (P := (ρ' : Measure (Vec d)))
    (X₁ := id) (X := id) aemeasurable_id aemeasurable_id fun a => by
      have h' := congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) (h a)
      simpa using h'
  simpa using this

/-- **Remark 5.3** for a sequence of laws: if the laws of `λ·X_n` converge for every `λ`, then the
laws of `X_n` are tight, they converge, and the limit has the limiting laws of `λ·X_n`. -/
private lemma exists_tendsto_seq {μ : ℕ → ProbabilityMeasure (Vec d)}
    {ν : Vec d → ProbabilityMeasure ℝ}
    (h : ∀ a, Tendsto (fun n => (μ n).map (fun x => dot a x)) atTop
      (𝓝 (ν a))) :
    ∃ ρ : ProbabilityMeasure (Vec d), Tendsto μ atTop (𝓝 ρ) ∧
      ∀ a, ρ.map (fun x => dot a x) = ν a := by
  -- tightness, through `EuclideanSpace ℝ (Fin d)`
  have hcoord : ∀ (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) (n : ℕ),
      (μ n : Measure (Vec d)).map (EuclideanSpace.equiv (Fin d) ℝ).symm
          {x | r < ‖inner ℝ y x‖} ≤
        ((μ n).map (fun x => dot (EuclideanSpace.equiv (Fin d) ℝ y) x) :
          Measure ℝ) {t | r ≤ |t|} := by
    intro y r n
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
        (measurableSet_lt measurable_const (by fun_prop)),
      Measure.map_apply (continuous_dot_vec (EuclideanSpace.equiv (Fin d) ℝ y)).measurable
        (measurableSet_le measurable_const (by fun_prop))]
    refine measure_mono fun x hx => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
    rw [real_inner_comm, inner_euclideanSpace_equiv_symm_left] at hx
    exact hx.le
  have hlimsup : ∀ y : EuclideanSpace ℝ (Fin d), Tendsto
      (fun r : ℝ => limsup (fun n => (μ n : Measure (Vec d)).map
        (EuclideanSpace.equiv (Fin d) ℝ).symm {x | r < ‖inner ℝ y x‖}) atTop) atTop (𝓝 0) := by
    intro y
    have hν : Tendsto (fun r : ℝ =>
        (ν (EuclideanSpace.equiv (Fin d) ℝ y) : Measure ℝ) {t | r - 1 < ‖t‖}) atTop (𝓝 0) := by
      have h0 := tendsto_measure_norm_gt_of_isTightMeasureSet
        (isTightMeasureSet_singleton (μ := (ν (EuclideanSpace.equiv (Fin d) ℝ y) : Measure ℝ)))
      simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h0
      exact h0.comp (tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun a ha => by linarith⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hν
      (fun _ => zero_le) fun r => ?_
    calc limsup (fun n => (μ n : Measure (Vec d)).map
          (EuclideanSpace.equiv (Fin d) ℝ).symm {x | r < ‖inner ℝ y x‖}) atTop
        ≤ limsup (fun n => ((μ n).map (fun x => dot (EuclideanSpace.equiv (Fin d) ℝ y) x) :
            Measure ℝ) {t | r ≤ |t|}) atTop := limsup_le_limsup (Eventually.of_forall (hcoord y r))
      _ ≤ (ν (EuclideanSpace.equiv (Fin d) ℝ y) : Measure ℝ) {t | r ≤ |t|} :=
          ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
            (h (EuclideanSpace.equiv (Fin d) ℝ y)) (isClosed_le continuous_const continuous_abs)
      _ ≤ (ν (EuclideanSpace.equiv (Fin d) ℝ y) : Measure ℝ) {t | r - 1 < ‖t‖} :=
          measure_mono fun t ht => by
            simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at ht ⊢
            linarith
  have hE : IsTightMeasureSet (Set.range fun n =>
      (μ n : Measure (Vec d)).map (EuclideanSpace.equiv (Fin d) ℝ).symm) :=
    isTightMeasureSet_range_of_tendsto_limsup_inner ℝ hlimsup
  have hV : IsTightMeasureSet {(ρ : Measure (Vec d)) | ρ ∈ Set.range μ} := by
    refine (hE.map (EuclideanSpace.equiv (Fin d) ℝ).continuous).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show Measure.map (EuclideanSpace.equiv (Fin d) ℝ)
      (Measure.map (EuclideanSpace.equiv (Fin d) ℝ).symm (μ n : Measure (Vec d))) = μ n
    rw [Measure.map_map (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable]
    simp
  have hK := isCompact_closure_of_isTightMeasureSet hV
  have hmem : ∀ᶠ n in atTop, μ n ∈ closure (Set.range μ) :=
    Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩
  -- limit points have the limiting laws of `λ·X_n`
  have hproj : ∀ ρ, MapClusterPt ρ atTop μ → ∀ a,
      ρ.map (fun x => dot a x) = ν a := by
    intro ρ hρ a
    obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hρ
    exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hU (continuous_dot_vec a))
      ((h a).mono_left hUl)
  obtain ⟨ρ₀, -, hρ₀⟩ := hK.exists_mapClusterPt (f := atTop) (u := μ)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩)))
  refine ⟨ρ₀, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun ρ _ hρ => ?_, hproj ρ₀ hρ₀⟩
  exact eq_of_forall_map_dot_eq fun a => (hproj ρ hρ a).trans (hproj ρ₀ hρ₀ a).symm

/-- **Remark 5.3** for laws along a countably generated filter. -/
private lemma exists_tendsto_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] {μ : ι → ProbabilityMeasure (Vec d)} {ν : Vec d → ProbabilityMeasure ℝ}
    (h : ∀ a, Tendsto (fun i => (μ i).map (fun x => dot a x)) l (𝓝 (ν a))) :
    ∃ ρ : ProbabilityMeasure (Vec d), Tendsto μ l (𝓝 ρ) ∧
      ∀ a, ρ.map (fun x => dot a x) = ν a := by
  obtain ⟨x, hx⟩ := exists_seq_tendsto l
  obtain ⟨ρ, -, hρ⟩ := exists_tendsto_seq (μ := fun n => μ (x n)) fun a => (h a).comp hx
  refine ⟨ρ, tendsto_of_seq_tendsto fun y hy => ?_, hρ⟩
  obtain ⟨ρ', hρ'1, hρ'2⟩ := exists_tendsto_seq (μ := fun n => μ (y n)) fun a => (h a).comp hy
  rwa [eq_of_forall_map_dot_eq fun a => (hρ'2 a).trans (hρ a).symm] at hρ'1

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → Vec d}

private lemma map_dot_eq (hX : ∀ i, AEMeasurable (X i) (P i)) (a : Vec d) (i : ι) :
    ProbabilityMeasure.map (⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure (Vec d))
      (fun x => dot a x) =
      ⟨(P i).map (fun ω => dot a (X i ω)), inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  show ((P i).map (X i)).map (fun x => dot a x) = (P i).map (fun ω => dot a (X i ω))
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_dot_vec a).aemeasurable (hX i)]
  rfl

/-- **Remark 5.3**: if `λ·X_i` converges in law for every `λ ∈ ℝ^d` (along a countably generated
filter), then `X_i` converges in law to some random vector `X`; by continuity, `λ·X_i → λ·X` in
law for every `λ`. -/
theorem remark_5_3 [l.IsCountablyGenerated] [l.NeBot] (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : ∀ a : Vec d, ∃ ν : ProbabilityMeasure ℝ,
      TendstoInDistribution (fun i ω => dot a (X i ω)) l id P (ν : Measure ℝ)) :
    ∃ ρ : ProbabilityMeasure (Vec d), TendstoInDistribution X l id P (ρ : Measure (Vec d)) := by
  choose ν hν using h
  obtain ⟨ρ, hρ, -⟩ := exists_tendsto_filter (l := l)
    (μ := fun i => ⟨(P i).map (X i), inferInstance⟩) (ν := ν) fun a => by
      have h1 := (hν a).tendsto
      rw [mk_map_id_eq] at h1
      exact h1.congr fun i => (map_dot_eq hX a i).symm
  refine ⟨ρ, ⟨hX, aemeasurable_id, ?_⟩⟩
  rw [mk_map_id_eq]
  exact hρ

/-- **The joint form used for Proposition 5.25**: if every linear combination `λ·X_i` satisfies
(5.106), that is, for every `λ₂` and `c > 0` there is `σ` with `λ·X_i = N(σ², λ₂, c)` eventually,
then `X_i` converges in law to a random vector `X` such that every `λ·X` is a centered Gaussian,
whose variance `σ(λ)²` satisfies `λ·X_i = N(σ(λ)², λ₂, c)` eventually for every `λ₂` and
`c > 0`. -/
theorem tendstoInDistribution_of_forall_isNearGaussian_dot [l.IsCountablyGenerated] [l.NeBot]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : ∀ a : Vec d, ∀ L c : ℝ, 0 < c → ∃ σ : ℝ,
      ∀ᶠ i in l, IsNearGaussian (P i) (fun ω => dot a (X i ω)) (σ ^ 2) L c) :
    ∃ ρ : ProbabilityMeasure (Vec d), TendstoInDistribution X l id P (ρ : Measure (Vec d)) ∧
      ∀ a : Vec d, ∃ σ : ℝ,
        (ρ : Measure (Vec d)).map (fun x => dot a x) = gaussianReal 0 (σ ^ 2).toNNReal ∧
        ∀ L c : ℝ, 0 < c →
          ∀ᶠ i in l, IsNearGaussian (P i) (fun ω => dot a (X i ω)) (σ ^ 2) L c := by
  have h1 := fun a => tendstoInDistribution_gaussianReal_of_isNearGaussian
    (fun i => (continuous_dot_vec a).measurable.comp_aemeasurable (hX i)) (h a)
  choose σ hσN hσT using h1
  obtain ⟨ρ, hρ, hproj⟩ := exists_tendsto_filter (l := l)
    (μ := fun i => ⟨(P i).map (X i), inferInstance⟩)
    (ν := fun a => ⟨gaussianReal 0 (σ a ^ 2).toNNReal, inferInstance⟩) fun a => by
      have h1 := (hσT a).tendsto
      rw [mk_map_id] at h1
      exact h1.congr fun i => (map_dot_eq hX a i).symm
  refine ⟨ρ, ⟨hX, aemeasurable_id, ?_⟩, fun a => ⟨σ a, ?_, hσN a⟩⟩
  · rw [mk_map_id_eq]
    exact hρ
  have := congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) (hproj a)
  simpa using this

end Vector

end QSH
