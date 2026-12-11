import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma823

/-!
# Section 8.6, Theorem 8.20, Step 1: the weighted `L²` estimate (8.90)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 8.20, Step 1 (AKM.txt 21138–21227): for `√t ⩾ Y_σ(y)`,
`‖(P(t, ·, y) − P̄(t, · − y)) exp(α|· − y|²/(4t))‖_{L²(ℝ^d)} ⩽ C t^{−d/4 − ν}`.

Deterministic form (`theorem_8_20_L2_of_scale`), in the style of Lemmas 8.22–8.25: the
correctors satisfy (3.94), (3.85) and (6.8) at `y` above a scale `X ⩾ 1` with exponent `θ`
(the book's `δ(d − σ)`), (8.52) holds above a `1`-Lipschitz scale function `X_f` with
`X_f(y) ⩽ X`, and `X² ⩽ t^{1−κ}`. Lemmas 8.22 and 8.25 enter as the hypotheses
`lemma_8_22_statement`, `lemma_8_25_statement` (cards q31g4 and q31g8 are in progress); Lemma 8.23
is `lemma_8_23`.

**Naming.** The book's time-split parameter `θ` (`s := t^{1−θ}`) is `κ` here
(`theorem820SplitExponent d θ = θ/(2(d + 2))`), because `θ` is the corrector exponent of the
statements. The book's exponent `δ(d − σ)` is `θ/2` here (Lemmas 8.23 and 8.25 give `s^{−θ/2}`,
(8.82) gives `√t^{1−θ}`), so the book's choice `δ(2 + d)⁻¹(d − σ) ∧ (d − σ)/(2σ) ∧ ½` (AKM 21225)
is `θ/(2(d + 2))` up to the last two caps, which belong to the random layer
(`Theorem820Random.lean`). The exponent of (8.90) is `ν = κ/2`.

The proof follows the print.

1. `s := t^{1−κ}` and the decomposition of `P − P̄` into `v`, `P − Q`, `w` and `H − P̄`
   (AKM 21146–21149). Since `w = H − Q − v` (8.85), the identity is
   `P − P̄ = (P − Q) − v − w + (H − P̄)` (the print has `+v`, a sign slip that the triangle
   inequality does not see).
2. Lemma 8.23 for `v`, Lemma 8.22 for `P − Q`, Lemma 8.25 with `ε = ½` for `w`, and (3.94) of
   Remark 3.19 with the bound on `∂_kP̄` for `H − P̄`, as printed (21158–21212). The pointwise
   bounds by `gaussianDecay α₁ t (x − y)`, `α₁ = (α + Λ⁻¹)/2 > α`, become weighted `L²` bounds
   by the Gaussian integral (`eLpNorm_mul_exp_le_of_ae_abs_le`).
3. Combining the four bounds (21213–21227).

Filled gaps (marked in the docstrings):
* the bound on `H − P̄` (21198–21212) is (8.82) of Lemma 8.23 at the time `t`
  (`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`), the bound
  `√t |∂_kP̄| ⩽ C gaussianDecay α₂ t` and the absorption of `1 + |x − y|/√t` by lowering the
  exponent from `α₂` to `α₁` (`one_add_mul_gaussianDecay_le`);
* Lemma 8.22 needs `t ⩾ 3s`, i.e. `t^κ ⩾ 3`. For `t^κ < 3` the print gives nothing; there (8.47)
  and the Gaussian bound of `P̄` bound `|P − P̄|` by `C gaussianDecay α₁ t`, and
  `t^{−κ/2} > 3^{−1/2}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Gaussians -/

theorem continuous_euclideanSq_g9 : Continuous (euclideanSq : Vec d → ℝ) := by
  have h : (euclideanSq : Vec d → ℝ) = fun x => ∑ i, x i * x i := rfl
  rw [h]
  fun_prop

theorem continuous_gaussianDecay_g9 (α t : ℝ) :
    Continuous (gaussianDecay α t : Vec d → ℝ) := by
  show Continuous fun x : Vec d => t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x) / (4 * t))
  exact continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul continuous_euclideanSq_g9).neg.div_const _))

theorem continuous_homogenizedHeatKernel_g9 (A : Mat d) (t : ℝ) :
    Continuous (homogenizedHeatKernel A t) := by
  have hm : Continuous fun z : Vec d => A⁻¹.mulVec z :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hdot : Continuous fun z : Vec d => dot z (A⁻¹.mulVec z) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul ((continuous_apply i).comp hm)
  show Continuous fun z => (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(dot z (A⁻¹.mulVec z)) / (4 * t))
  exact continuous_const.mul (Real.continuous_exp.comp (hdot.neg.div_const _))

private theorem gaussianDecay_eq_mul_euclideanHeatKernel_g9 {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : Vec d) :
    gaussianDecay α t x = (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) x := by
  have hc : 0 < 4 * Real.pi / α := by positivity
  have hne : (4 * Real.pi / α) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have key : (4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((4 * Real.pi / α) ^ ((d : ℝ) / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  unfold gaussianDecay euclideanHeatKernel
  have h1 : 4 * Real.pi * (t / α) = (4 * Real.pi / α) * t := by ring
  have h2 : -euclideanSq x / (4 * (t / α)) = -(α * euclideanSq x) / (4 * t) := by
    rw [show 4 * (t / α) = 4 * t / α by ring, div_div_eq_mul_div]
    ring
  rw [h1, Real.mul_rpow hc.le ht.le, h2, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hc.le]
  linear_combination (-(t ^ (-((d : ℝ) / 2)) * Real.exp (-(α * euclideanSq x) / (4 * t)))) * key

theorem integrable_gaussianDecay_g9 {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (gaussianDecay α t : Vec d → ℝ) := by
  have h := (integrable_euclideanHeatKernel (d := d) (div_pos ht hα)).const_mul
    ((4 * Real.pi / α) ^ ((d : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (gaussianDecay_eq_mul_euclideanHeatKernel_g9 hα ht x).symm

theorem integral_gaussianDecay_g9 {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ x : Vec d, gaussianDecay α t x = (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  simp_rw [gaussianDecay_eq_mul_euclideanHeatKernel_g9 hα ht]
  rw [integral_const_mul, integral_euclideanHeatKernel (div_pos ht hα), mul_one]

/-- The square of the weighted envelope:
`(gaussianDecay β t w · exp(α|w|²/(4t)))² = t^{−d/2} gaussianDecay (2(β − α)) t w`. -/
theorem sq_gaussianDecay_mul_exp_eq {α β t : ℝ} (w : Vec d) :
    (gaussianDecay β t w * Real.exp (α * euclideanSq w / (4 * t))) ^ 2 =
      t ^ (-(d : ℝ) / 2) * gaussianDecay (2 * (β - α)) t w := by
  have hx : (Real.exp (-(β * euclideanSq w) / (4 * t)) *
      Real.exp (α * euclideanSq w / (4 * t))) ^ 2 =
        Real.exp (-(2 * (β - α) * euclideanSq w) / (4 * t)) := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    ring
  unfold gaussianDecay
  calc (t ^ (-(d : ℝ) / 2) * Real.exp (-(β * euclideanSq w) / (4 * t)) *
        Real.exp (α * euclideanSq w / (4 * t))) ^ 2
      = t ^ (-(d : ℝ) / 2) * (t ^ (-(d : ℝ) / 2) * (Real.exp (-(β * euclideanSq w) / (4 * t)) *
          Real.exp (α * euclideanSq w / (4 * t))) ^ 2) := by ring
    _ = _ := by rw [hx]

/-- The constant `((4π/γ)^{d/2})^{1/2}` of the weighted Gaussian `L²` norm. -/
def weightedGaussianConst (d : ℕ) (γ : ℝ) : ℝ :=
  Real.sqrt ((4 * Real.pi / γ) ^ ((d : ℝ) / 2))

theorem weightedGaussianConst_nonneg (γ : ℝ) : 0 ≤ weightedGaussianConst d γ :=
  Real.sqrt_nonneg _

/-- **The weighted `L²` norm of the envelope**: for `α < β`,
`‖gaussianDecay β t (· − y) exp(α|· − y|²/(4t))‖_{L²} = c(d, β − α) t^{−d/4}`. -/
theorem memLp_and_eLpNorm_gaussianDecay_mul_exp {α β t : ℝ} (hαβ : α < β) (ht : 0 < t)
    (y : Vec d) :
    MemLp (fun x => gaussianDecay β t (x - y) * Real.exp (α * euclideanSq (x - y) / (4 * t)))
      2 volume ∧
    eLpNorm (fun x => gaussianDecay β t (x - y) * Real.exp (α * euclideanSq (x - y) / (4 * t)))
      2 volume = ENNReal.ofReal (weightedGaussianConst d (2 * (β - α)) * t ^ (-(d : ℝ) / 4)) := by
  have hγ : 0 < 2 * (β - α) := by linarith
  set g : Vec d → ℝ := fun x => gaussianDecay β t (x - y) *
    Real.exp (α * euclideanSq (x - y) / (4 * t)) with hg
  have hcont : Continuous g := by
    refine ((continuous_gaussianDecay_g9 β t).comp (continuous_id.sub continuous_const)).mul ?_
    exact Real.continuous_exp.comp ((continuous_const.mul
      (continuous_euclideanSq_g9.comp (continuous_id.sub continuous_const))).div_const _)
  have hsq : ∀ x, g x ^ 2 = t ^ (-(d : ℝ) / 2) * gaussianDecay (2 * (β - α)) t (x - y) :=
    fun x => sq_gaussianDecay_mul_exp_eq (x - y)
  have hint : Integrable (fun x => g x ^ 2) := by
    simp_rw [hsq]
    exact ((integrable_gaussianDecay_g9 hγ ht).comp_sub_right y).const_mul _
  have hmem : MemLp g 2 volume := (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hint
  refine ⟨hmem, ?_⟩
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have e0 : ∀ x, ‖g x‖ ^ ((2 : ℝ≥0∞).toReal) = g x ^ 2 := fun x => by
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have e1 : ∫ x, ‖g x‖ ^ ((2 : ℝ≥0∞).toReal) =
      t ^ (-(d : ℝ) / 2) * (4 * Real.pi / (2 * (β - α))) ^ ((d : ℝ) / 2) := by
    simp_rw [e0, hsq]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun x => gaussianDecay (2 * (β - α)) t x) y,
      integral_gaussianDecay_g9 hγ ht]
  rw [e1, ENNReal.toReal_ofNat, Real.mul_rpow (Real.rpow_nonneg ht.le _) (by positivity),
    ← Real.rpow_mul ht.le, weightedGaussianConst, Real.sqrt_eq_rpow, mul_comm]
  congr 2
  all_goals ring

/-- **A pointwise Gaussian bound gives the weighted `L²` bound**: if
`|f(x)| ⩽ M gaussianDecay β t (x − y)` almost everywhere and `α < β`, then
`‖f exp(α|· − y|²/(4t))‖_{L²} ⩽ M c(d, β − α) t^{−d/4}`. -/
theorem eLpNorm_mul_exp_le_of_ae_abs_le {α β t M : ℝ} (hαβ : α < β) (ht : 0 < t) (hM : 0 ≤ M)
    (y : Vec d) {f : Vec d → ℝ}
    (hfm : AEStronglyMeasurable (fun x => f x * Real.exp (α * euclideanSq (x - y) / (4 * t))))
    (hf : ∀ᵐ x, |f x| ≤ M * gaussianDecay β t (x - y)) :
    eLpNorm (fun x => f x * Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ≤
      ENNReal.ofReal (M * weightedGaussianConst d (2 * (β - α)) * t ^ (-(d : ℝ) / 4)) := by
  obtain ⟨-, hE⟩ := memLp_and_eLpNorm_gaussianDecay_mul_exp (d := d) hαβ ht y
  have hfun : (fun x => M * (gaussianDecay β t (x - y) *
      Real.exp (α * euclideanSq (x - y) / (4 * t)))) = M • (fun x => gaussianDecay β t (x - y) *
        Real.exp (α * euclideanSq (x - y) / (4 * t))) := rfl
  calc eLpNorm (fun x => f x * Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume
      ≤ eLpNorm (fun x => M * (gaussianDecay β t (x - y) *
          Real.exp (α * euclideanSq (x - y) / (4 * t)))) 2 volume := by
        refine eLpNorm_mono_ae hfm ?_
        filter_upwards [hf] with x hx
        have hg := gaussianDecay_nonneg (α := β) ht (x - y)
        have hE0 := Real.exp_pos (α * euclideanSq (x - y) / (4 * t))
        have hMg : 0 ≤ M * (gaussianDecay β t (x - y) *
            Real.exp (α * euclideanSq (x - y) / (4 * t))) := by positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hMg, abs_mul,
          abs_of_pos hE0, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hx hE0.le
    _ = ENNReal.ofReal M * eLpNorm (fun x => gaussianDecay β t (x - y) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume := by
        rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hM]
    _ = _ := by
        rw [hE, ← ENNReal.ofReal_mul hM, mul_assoc]

/-! ## Combining the four terms -/

/-- **Step 1, the combination** (AKM 21146–21149, 21213–21227): with `w = H − Q − v` (8.85),
`P − P̄ = (P − Q) − v − w + (H − P̄)`; pointwise Gaussian bounds on `Q − P`, `v`, `H − P̄` and the
weighted `L²` bound on `w` give the weighted `L²` bound on `P − P̄`. -/
theorem eLpNorm_sub_mul_exp_le_of_pieces {α β t c₁ c₂ c₃ c₄ e : ℝ} (hαβ : α < β) (ht : 0 < t)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (he : 0 ≤ e) (y : Vec d)
    {Pf Pb Qf vf Hf : Vec d → ℝ}
    (hPQ : ∀ x, |Qf x - Pf x| ≤ c₁ * e * gaussianDecay β t (x - y))
    (hv : ∀ x, |vf x| ≤ c₂ * e * gaussianDecay β t (x - y))
    (hH : ∀ᵐ x, |Hf x - Pb x| ≤ c₃ * e * gaussianDecay β t (x - y))
    (hPm : AEStronglyMeasurable
      (fun x => (Pf x - Pb x) * Real.exp (α * euclideanSq (x - y) / (4 * t))))
    (hwm : AEStronglyMeasurable
      (fun x => (Hf x - Qf x - vf x) * Real.exp (α * euclideanSq (x - y) / (4 * t))))
    (hw : eLpNorm (fun x => (Hf x - Qf x - vf x) * Real.exp (α * euclideanSq (x - y) / (4 * t)))
      2 volume ≤ ENNReal.ofReal (c₄ * e * t ^ (-(d : ℝ) / 4))) :
    eLpNorm (fun x => (Pf x - Pb x) * Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ≤
      ENNReal.ofReal (((c₁ + c₂ + c₃) * weightedGaussianConst d (2 * (β - α)) + c₄) * e *
        t ^ (-(d : ℝ) / 4)) := by
  set W : Vec d → ℝ := fun x => Real.exp (α * euclideanSq (x - y) / (4 * t)) with hW
  set c := weightedGaussianConst d (2 * (β - α)) with hc
  have hc0 : 0 ≤ c := weightedGaussianConst_nonneg _
  have htd : 0 ≤ t ^ (-(d : ℝ) / 4) := Real.rpow_nonneg ht.le _
  have hsplit : (fun x => (Pf x - Pb x) * W x) =
      (fun x => ((Pf x - Qf x) - vf x + (Hf x - Pb x)) * W x) -
        (fun x => (Hf x - Qf x - vf x) * W x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  have hA : ∀ᵐ x, |(Pf x - Qf x) - vf x + (Hf x - Pb x)| ≤
      (c₁ + c₂ + c₃) * e * gaussianDecay β t (x - y) := by
    filter_upwards [hH] with x hx
    have h1 := hPQ x
    rw [abs_sub_comm] at h1
    have h2 := hv x
    calc |(Pf x - Qf x) - vf x + (Hf x - Pb x)|
        ≤ |Pf x - Qf x| + |vf x| + |Hf x - Pb x| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ c₁ * e * gaussianDecay β t (x - y) + c₂ * e * gaussianDecay β t (x - y) +
          c₃ * e * gaussianDecay β t (x - y) := by gcongr
      _ = (c₁ + c₂ + c₃) * e * gaussianDecay β t (x - y) := by ring
  have hAm : AEStronglyMeasurable
      (fun x => ((Pf x - Qf x) - vf x + (Hf x - Pb x)) * W x) := by
    have h := hPm.add hwm
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hW]
    ring
  have hAL := eLpNorm_mul_exp_le_of_ae_abs_le (d := d) hαβ ht (by positivity) y hAm hA
  rw [hsplit]
  refine (eLpNorm_sub_le (by norm_num)).trans ?_
  refine (add_le_add hAL hw).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ## Step 1: (8.90) -/

/-- **The time-split exponent** `κ = θ/(2(d + 2))`: the book's `θ` of Step 1 (`s := t^{1−θ}`),
renamed because `θ` is the corrector exponent here (the book's `δ(d − σ)`). -/
def theorem820SplitExponent (d : ℕ) (θ : ℝ) : ℝ := θ / (2 * ((d : ℝ) + 2))

private theorem euclideanNorm_unitVector_g9 (k : Fin d) : euclideanNorm (unitVector k) = 1 := by
  change Real.sqrt (∑ i, (Pi.single k (1 : ℝ) : Vec d) i * (Pi.single k (1 : ℝ) : Vec d) i) = 1
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp

/-- **Theorem 8.20, Step 1, (8.90)**, deterministic form (AKM 21138–21227). For `d ≥ 2`,
`θ ∈ (0, 1]`, `α ∈ (0, Λ⁻¹)`, the constants `CA` of (8.47), `CG` of (8.52) and `K` of (3.85),
(3.94), (6.8), there is `C` such that, for `a`, `aBar`, `cd`, `P` as in Lemmas 8.22–8.25, a
`1`-Lipschitz `X_f` above which (8.52) holds, `y` at which the correctors satisfy (3.94), (3.85)
and (6.8) above `X ⩾ 1` with `0 ⩽ X_f(y) ⩽ X`, and `t` with `X² ⩽ t^{1−κ}`, `κ = θ/(2(d + 2))`:
`‖(P(t, ·, y) − P̄(t, · − y)) exp(α|· − y|²/(4t))‖_{L²(ℝ^d)} ⩽ C t^{−d/4 − κ/2}`.

ROUTE DEVIATION (erratum 8.20-s, ruled fix (a)): the print claims that `√t ⩾ Y_σ(y) =
X_{(σ+d)/2}(y)^{1+θ}` implies `√s ⩾ X_{(σ+d)/2}(y)`, `s = t^{1−θ}` (AKM 21125, 21149–21150); it
gives only `√s ⩾ X^{1−θ²}`. With the ruled `Y_σ := X^{1/(1−θ)}` the implication holds and Step 1
is verbatim; here its conclusion is the hypothesis `X² ⩽ t^{1−κ}`. Lemmas 8.22 and 8.25 are the
hypotheses `h822`, `h825` (their proofs are cards q31g4 and q31g8).

Filled gaps: the bound on `H − P̄` (from (8.82) at the time `t`, the bound of `∂_kP̄` and the
absorption of `1 + |x − y|/√t`), and the times with `t^κ < 3` (where `t < 3s` and Lemma 8.22 does
not apply), bounded by (8.47) and the Gaussian bound of `P̄`. -/
theorem theorem_8_20_L2_of_scale (h822 : lemma_8_22_statement) (h825 : lemma_8_25_statement)
    (d : ℕ) (Λ : ℝ) (hd : 2 ≤ d) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (α : ℝ) (hα : 0 < α)
    (hαΛ : α < Λ⁻¹) (CA CG CE : ℝ → ℝ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      HomogenizedMatrixBounds aBar Λ →
      ∀ (cd : CorrectorData a aBar) (P : ℝ → Vec d → Vec d → ℝ)
        (DP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      HasGreenSemigroupProperty P → IsNashAronsonBounded Λ P CA →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
      ∀ Xf : Vec d → ℝ, (∀ z w : Vec d, Xf z ≤ Xf w + euclideanNorm (z - w)) →
      GreenGradientDecayAbove Λ DP Xf CG →
      ∀ (y : Vec d) (X : ℝ), 1 ≤ X → 0 ≤ Xf y → Xf y ≤ X →
      CorrectorOscillationAbove cd.φ y X θ K → CorrectorL2Above cd.φ y X θ K →
      FluxCorrectorL2Above cd.S y X θ K →
      ∀ t : ℝ, 0 < t → X ^ 2 ≤ t ^ (1 - theorem820SplitExponent d θ) →
        MemLp (fun x => (P t x y - homogenizedHeatKernel aBar t (x - y)) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
        eLpNorm (fun x => (P t x y - homogenizedHeatKernel aBar t (x - y)) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ≤
        ENNReal.ofReal (C * t ^ (-(d : ℝ) / 4 - theorem820SplitExponent d θ / 2)) := by
  set κ := theorem820SplitExponent d θ with hκ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ0 : 0 < κ := div_pos hθ (by linarith)
  have hκd : κ * (2 * ((d : ℝ) + 2)) = θ := by
    rw [hκ, theorem820SplitExponent]
    exact div_mul_cancel₀ θ (by positivity)
  have hk4 : κ * ((d : ℝ) + 4) ≤ θ := by
    nlinarith [mul_nonneg hκ0.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hκθ : κ ≤ θ / 6 := by nlinarith [mul_le_mul_of_nonneg_left hd2 hκ0.le]
  have hΛ : 0 < Λ⁻¹ := hα.trans hαΛ
  set α₁ := (α + Λ⁻¹) / 2 with hα₁
  set α₂ := (α₁ + Λ⁻¹) / 2 with hα₂
  have hαα₁ : α < α₁ := by linarith
  have hα₁Λ : α₁ < Λ⁻¹ := by linarith
  have hα₁α₂ : α₁ < α₂ := by linarith
  have hα₂Λ : α₂ < Λ⁻¹ := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := h822 d Λ hd α₁ (by linarith) hα₁Λ CA CG CE
  obtain ⟨C₂, hC₂, h2⟩ := lemma_8_23 d Λ hd θ hθ hθ1 α₁ (by linarith) hα₁Λ CA K
  obtain ⟨C₄, hC₄, h4⟩ := h825 d Λ hd θ hθ hθ1 α hα.le hαΛ (1 / 2) (by norm_num) le_rfl CA K
  obtain ⟨Cb, hCb, hb⟩ :=
    exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (⟨by linarith, hα₁Λ⟩ : α₁ ∈ Ioo 0 Λ⁻¹)
  obtain ⟨CD, hCD, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) (⟨by linarith, hα₂Λ⟩ : α₂ ∈ Ioo 0 Λ⁻¹)
  set ε := (α₂ - α₁) / 4 with hε
  have hε0 : 0 < ε := by linarith
  set A₀ := 2 * |K| * (1 + correctorHeatAverageConst d) with hA₀
  have hA₀0 : 0 ≤ A₀ := by
    have := correctorHeatAverageConst_nonneg (d := d)
    positivity
  set c₃ := (d : ℝ) * (A₀ * CD * (1 + 1 / (4 * ε))) with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  set c := weightedGaussianConst d (2 * (α₁ - α)) with hc
  have hc0 : 0 ≤ c := weightedGaussianConst_nonneg _
  set Kl := (C₁ + C₂ + c₃) * c + C₄ with hKl
  have hKl0 : 0 ≤ Kl := by positivity
  set Ks := Real.sqrt 3 * ((max (CA α₁) 0 + Cb) * c) with hKs
  have hKs0 : 0 ≤ Ks := by positivity
  refine ⟨Kl + Ks + 1, by positivity, ?_⟩
  intro a aBar hsymm hbd cd P DP DyP hP hDP hsg hNA hGE Xf hXf hGG y X hX1 hXf0 hXfX hosc hL2 hflux
    t ht hXt
  set f : Vec d → ℝ := fun x => (P t x y - homogenizedHeatKernel aBar t (x - y)) *
    Real.exp (α * euclideanSq (x - y) / (4 * t)) with hf
  have hcontP : Continuous fun x => P t x y := by
    have h := hP.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      (fun x : Vec d =>
        (⟨ht, mem_univ _⟩ : (t, x, y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d × Vec d))))
    exact h
  have hcontf : Continuous f := by
    refine (hcontP.sub ((continuous_homogenizedHeatKernel_g9 aBar t).comp
      (continuous_id.sub continuous_const))).mul ?_
    exact Real.continuous_exp.comp ((continuous_const.mul
      (continuous_euclideanSq_g9.comp (continuous_id.sub continuous_const))).div_const _)
  have htd : 0 ≤ t ^ (-(d : ℝ) / 4) := Real.rpow_nonneg ht.le _
  have hsplitexp : t ^ (-(d : ℝ) / 4 - κ / 2) = t ^ (-(d : ℝ) / 4) * t ^ (-κ / 2) := by
    rw [← Real.rpow_add ht]
    ring_nf
  suffices hE : eLpNorm f 2 volume ≤
      ENNReal.ofReal ((Kl + Ks + 1) * t ^ (-(d : ℝ) / 4 - κ / 2)) by
    exact ⟨lt_of_le_of_lt hE ENNReal.ofReal_lt_top, hE⟩
  by_cases hsmall : t ^ κ < 3
  · -- the times `t^κ < 3`: (8.47) and the Gaussian bound of `P̄`
    have hCA0 : 0 ≤ max (CA α₁) 0 := le_max_right _ _
    have hpt : ∀ x, |P t x y - homogenizedHeatKernel aBar t (x - y)| ≤
        (max (CA α₁) 0 + Cb) * gaussianDecay α₁ t (x - y) := by
      intro x
      have hg := gaussianDecay_nonneg (α := α₁) ht (x - y)
      have h1 := hNA α₁ (by linarith) hα₁Λ t ht x y
      have h2 := hb aBar hsymm hbd t ht (x - y)
      calc |P t x y - homogenizedHeatKernel aBar t (x - y)|
          ≤ |P t x y| + |homogenizedHeatKernel aBar t (x - y)| := abs_sub _ _
        _ ≤ max (CA α₁) 0 * gaussianDecay α₁ t (x - y) + Cb * gaussianDecay α₁ t (x - y) := by
            rw [abs_of_nonneg h2.1]
            refine add_le_add (h1.trans ?_) h2.2
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hg
        _ = _ := by ring
    have hL := eLpNorm_mul_exp_le_of_ae_abs_le (d := d) hαα₁ ht (by positivity) y
      hcontf.aestronglyMeasurable (Eventually.of_forall hpt)
    refine hL.trans (ENNReal.ofReal_le_ofReal ?_)
    -- `1 ⩽ √3 t^{−κ/2}`
    have hκ2 : t ^ (κ / 2) ≤ Real.sqrt 3 := by
      rw [show κ / 2 = κ * (1 / 2) by ring, Real.rpow_mul ht.le, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hsmall.le
    have hpos : 0 < t ^ (κ / 2) := Real.rpow_pos_of_pos ht _
    have hneg : t ^ (-κ / 2) = (t ^ (κ / 2))⁻¹ := by
      rw [show -κ / 2 = -(κ / 2) by ring, Real.rpow_neg ht.le]
    have h3 : 1 ≤ Real.sqrt 3 * t ^ (-κ / 2) := by
      rw [hneg, ← div_eq_mul_inv, one_le_div hpos]
      exact hκ2
    rw [hsplitexp]
    have hM : 0 ≤ (max (CA α₁) 0 + Cb) * c * t ^ (-(d : ℝ) / 4) := by positivity
    calc (max (CA α₁) 0 + Cb) * c * t ^ (-(d : ℝ) / 4)
        ≤ (max (CA α₁) 0 + Cb) * c * t ^ (-(d : ℝ) / 4) * (Real.sqrt 3 * t ^ (-κ / 2)) :=
          le_mul_of_one_le_right hM h3
      _ = Ks * (t ^ (-(d : ℝ) / 4) * t ^ (-κ / 2)) := by rw [hKs]; ring
      _ ≤ (Kl + Ks + 1) * (t ^ (-(d : ℝ) / 4) * t ^ (-κ / 2)) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          have := Real.rpow_nonneg ht.le (-κ / 2)
          positivity
  · -- the times `t^κ ⩾ 3`: `s = t^{1−κ}` and Lemmas 8.22, 8.23, 8.25
    rw [not_lt] at hsmall
    set s := t ^ (1 - κ) with hs_def
    have hs : 0 < s := Real.rpow_pos_of_pos ht _
    have hts : s * t ^ κ = t := by
      rw [hs_def, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
    have h3s : 3 * s ≤ t := by
      calc 3 * s ≤ t ^ κ * s := mul_le_mul_of_nonneg_right hsmall hs.le
        _ = t := by rw [mul_comm, hts]
    have hst : s < t := by linarith
    have ht1 : 1 ≤ t := by
      by_contra h
      rw [not_le] at h
      have := Real.rpow_le_one ht.le h.le hκ0.le
      linarith
    have hXs : X ^ 2 ≤ s := hXt
    have hXfs : Xf y ^ 2 ≤ s := (pow_le_pow_left₀ hXf0 hXfX 2).trans hXs
    have hX0 : 0 ≤ X := by linarith
    have hXsqrt : X ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq hX0]
      exact Real.sqrt_le_sqrt (hXs.trans hst.le)
    set e := t ^ (-κ / 2) with he_def
    have he0 : 0 ≤ e := Real.rpow_nonneg ht.le _
    -- `√(s/t) = t^{−κ/2}`
    have hsdt : Real.sqrt (s / t) = e := by
      have : s / t = t ^ (-κ) := by
        have hk : 0 < t ^ κ := Real.rpow_pos_of_pos ht _
        rw [hs_def, Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg ht.le]
        field_simp
      rw [this, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, he_def]
      ring_nf
    -- the exponent of `v`: `s^{−θ/2} ⩽ t^{−κ/2}`
    have hsθ : s ^ (-θ / 2) ≤ e := by
      rw [hs_def, ← Real.rpow_mul ht.le, he_def]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      have hκθ' : κ * θ ≤ κ := mul_le_of_le_one_right hκ0.le hθ1
      have e1 : (1 - κ) * (-θ / 2) = -θ / 2 + κ * θ / 2 := by ring
      rw [e1]
      linarith
    -- the exponent of `w`
    have hw_exp : s ^ (-(d : ℝ) / 4 - θ / 2) * (t / s) ^ (1 / 2 : ℝ) ≤
        e * t ^ (-(d : ℝ) / 4) := by
      have hts' : t / s = t ^ κ := by
        rw [div_eq_iff hs.ne']
        linarith [hts]
      rw [hts', hs_def, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
        he_def, ← Real.rpow_add ht]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      have hκθ' : κ * θ ≤ κ := mul_le_of_le_one_right hκ0.le hθ1
      have e1 : (1 - κ) * (-(d : ℝ) / 4 - θ / 2) + κ * (1 / 2) =
          -(d : ℝ) / 4 - θ / 2 + κ * ((d : ℝ) + 4) / 4 + κ * θ / 2 - κ / 2 := by ring
      have e2 : -κ / 2 + -(d : ℝ) / 4 = -(d : ℝ) / 4 - κ / 2 := by ring
      rw [e1, e2]
      linarith
    -- the corrector family
    have hfam : IsCoordinateCorrectorFamily a cd.φ cd.Dφ := fun k =>
      ⟨cd.corrector_h1 _ (euclideanNorm_unitVector_g9 k),
        cd.corrector_divergence _ (euclideanNorm_unitVector_g9 k)⟩
    -- `Q − P`: Lemma 8.22
    have hPQ : ∀ x, |greenInitialValueApprox aBar P t x s y - P t x y| ≤
        C₁ * e * gaussianDecay α₁ t (x - y) := by
      intro x
      have h := (h1 a aBar hsymm hbd P DP DyP hP hDP hsg hNA hGE Xf hXf hGG x y s t hs hXfs h3s).2
      rwa [hsdt] at h
    -- `v`: Lemma 8.23
    have hv : ∀ x, |greenCorrectorInitialError aBar cd.φ P t x s y| ≤
        C₂ * e * gaussianDecay α₁ t (x - y) := by
      intro x
      have h := (h2 a aBar hsymm hbd P DP DyP hP hsg hNA cd.φ cd.Dφ hfam y X hX1 hosc x s t hXs
        hst).2
      refine h.trans ?_
      have hg := gaussianDecay_nonneg (α := α₁) ht (x - y)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsθ hC₂.le) hg
    -- `w`: Lemma 8.25 with `ε = ½`
    have h4' := h4 a aBar hsymm hbd cd P DP DyP hP hsg hNA y X hX1 hosc hL2 hflux s t hXs hst
    have hwm : AEStronglyMeasurable (fun x => (greenTwoScaleExpansion aBar cd.φ t x y -
        greenInitialValueApprox aBar P t x s y - greenCorrectorInitialError aBar cd.φ P t x s y) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) volume :=
      h4'.2.2.1.aestronglyMeasurable
    have hw : eLpNorm (fun x => (greenTwoScaleExpansion aBar cd.φ t x y -
        greenInitialValueApprox aBar P t x s y - greenCorrectorInitialError aBar cd.φ P t x s y) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ≤
        ENNReal.ofReal (C₄ * e * t ^ (-(d : ℝ) / 4)) := by
      refine h4'.2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_exp hC₄.le
    -- `H − P̄`: (8.82) at the time `t` and the bound of `∂_kP̄` (filled gap)
    have hH : ∀ᵐ x, |greenTwoScaleExpansion aBar cd.φ t x y - homogenizedHeatKernel aBar t (x - y)|
        ≤ c₃ * e * gaussianDecay α₁ t (x - y) := by
      have hk : ∀ k : Fin d, ∀ᵐ z, |cd.φ (unitVector k) z -
          heatKernelConvolution t (cd.φ (unitVector k)) y| ≤
            A₀ * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (z - y) / Real.sqrt t) := fun k =>
        (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ.le hosc ht hXsqrt k).2
      filter_upwards [ae_all_iff.2 hk] with x hx
      have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
      have hrθ : Real.sqrt t ^ (-θ) ≤ e := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, he_def]
        refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
        linarith
      have hr1 : Real.sqrt t ^ (1 - θ) = Real.sqrt t * Real.sqrt t ^ (-θ) := by
        rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
      have habs := one_add_mul_gaussianDecay_le (d := d) (β := α₂) hε0 ht (x - y)
      rw [show α₂ - 4 * ε = α₁ by rw [hε]; ring] at habs
      have hterm : ∀ k : Fin d, |(cd.φ (unitVector k) x -
          heatKernelConvolution t (cd.φ (unitVector k)) y) *
            coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)| ≤
          A₀ * CD * (1 + 1 / (4 * ε)) * e * gaussianDecay α₁ t (x - y) := by
        intro k
        have hDk := hD aBar hsymm hbd t ht (x - y) k
        have hu : 0 ≤ 1 + euclideanNorm (x - y) / Real.sqrt t := by
          have := Real.sqrt_nonneg (euclideanSq (x - y))
          have : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
          positivity
        have hrθ0 : 0 ≤ Real.sqrt t ^ (-θ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
        have hg2 := gaussianDecay_nonneg (α := α₂) ht (x - y)
        have hg1 := gaussianDecay_nonneg (α := α₁) ht (x - y)
        rw [abs_mul]
        calc |cd.φ (unitVector k) x - heatKernelConvolution t (cd.φ (unitVector k)) y| *
              |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)|
            ≤ (A₀ * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (x - y) / Real.sqrt t)) *
              |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)| :=
              mul_le_mul_of_nonneg_right (hx k) (abs_nonneg _)
          _ = A₀ * Real.sqrt t ^ (-θ) * (1 + euclideanNorm (x - y) / Real.sqrt t) *
              (Real.sqrt t * |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)|) := by
              rw [hr1]; ring
          _ ≤ A₀ * Real.sqrt t ^ (-θ) * (1 + euclideanNorm (x - y) / Real.sqrt t) *
              (CD * gaussianDecay α₂ t (x - y)) := by gcongr
          _ = A₀ * CD * Real.sqrt t ^ (-θ) *
              ((1 + euclideanNorm (x - y) / Real.sqrt t) * gaussianDecay α₂ t (x - y)) := by ring
          _ ≤ A₀ * CD * Real.sqrt t ^ (-θ) * ((1 + 1 / (4 * ε)) * gaussianDecay α₁ t (x - y)) := by
              gcongr
          _ ≤ A₀ * CD * e * ((1 + 1 / (4 * ε)) * gaussianDecay α₁ t (x - y)) := by gcongr
          _ = A₀ * CD * (1 + 1 / (4 * ε)) * e * gaussianDecay α₁ t (x - y) := by ring
      have hHP : greenTwoScaleExpansion aBar cd.φ t x y - homogenizedHeatKernel aBar t (x - y) =
          ∑ k : Fin d, (cd.φ (unitVector k) x - heatKernelConvolution t (cd.φ (unitVector k)) y) *
            coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) := by
        unfold greenTwoScaleExpansion
        ring
      rw [hHP]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₃]
      ring
    have hL := eLpNorm_sub_mul_exp_le_of_pieces (d := d) hαα₁ ht hC₁.le hC₂.le hc₃0 hC₄.le he0 y
      (Pf := fun x => P t x y) (Pb := fun x => homogenizedHeatKernel aBar t (x - y))
      (Qf := fun x => greenInitialValueApprox aBar P t x s y)
      (vf := fun x => greenCorrectorInitialError aBar cd.φ P t x s y)
      (Hf := fun x => greenTwoScaleExpansion aBar cd.φ t x y) hPQ hv hH
      hcontf.aestronglyMeasurable hwm hw
    refine hL.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsplitexp]
    have hpos : 0 ≤ e * t ^ (-(d : ℝ) / 4) := by positivity
    calc ((C₁ + C₂ + c₃) * c + C₄) * e * t ^ (-(d : ℝ) / 4)
        = Kl * (t ^ (-(d : ℝ) / 4) * e) := by rw [hKl]; ring
      _ ≤ (Kl + Ks + 1) * (t ^ (-(d : ℝ) / 4) * e) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          positivity

end QSH
