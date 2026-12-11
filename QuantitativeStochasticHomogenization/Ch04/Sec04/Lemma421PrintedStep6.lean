import QuantitativeStochasticHomogenization.Ch04.Sec04.MatchedColumnDistances
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling

/-!
# Lemma 4.21, Step 6: the conclusion (4.91) from matched columns in `L²(Φ_r^δ)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.21, Step 6 (AKM 10461-10473): "Let `T : V_r^δ/ℝ → A₁/ℝ` be the linear mapping for which
`T(w_j) = u_j` ... By linearity, we deduce from (4.102) ... This gives us an estimate for the
second term on the left of (4.91). Since by (4.88), ... `dim(V_r^δ/ℝ) = dim(A₁/ℝ) = d`, we deduce
that `T` is within `O_s(C r^{−γ})` of an isometry. ... its inverse is within `O(h)` of an isometry
as well ... This observation yields the estimate for the first term on the left of (4.91)."

Defined here, verbatim from the frozen statement batch qa-289b: `truncatedHeatSq`
(`‖f‖²_{L²(Φ_r^δ)}` with the truncated heat kernel `Φ_r^δ = Φ_r 1_{B_T}` of (4.89)) and
`localizationDistance491` (the left-hand side of (4.91)).

The norm of `L²(Φ_r^δ)` on gradient fields is that of the `ℓ²`-product of `d` copies of
`L²(B_T)` after the rescaling `g ↦ √Φ_r g` (`heatTuple`, `norm_heatTuple_sq`). Step 6 is then
`directedDistances_of_matched` in this space: the columns `G_i` are the rescaled gradients of
`u_i = T(w_i) ∈ A₁`;
* `hclose` is (4.102) for each basis vector;
* `hspan`, `hmem` say that the `G_i` span the rescaled gradients of `A₁` (the dimension count of
  (4.88): `dim(A₁/ℝ) = d`);
* `hlow` is the lower bound which makes `T` "within `h` of an isometry".
  Filled gap: the print's "by linearity" divides by `‖∇w‖` uniformly in `w`, which needs a
  quantitative frame bound `μ` for the columns; (4.88) gives only linear independence. The
  hypothesis `hlow` supplies `μ` (to be `μ(d, Λ)` from `heatGram_lower_bound` at the assembly).

The conclusion is `localizationDistance491 W r ≤ 4ρ/μ` (`localizationDistance491_le_of_matched`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- `‖f‖²_{L²(Φ_r^δ)} = ∫_{B_T} Φ_r |f|²`, with the truncated heat kernel `Φ_r^δ = Φ_r 1_{B_T}`
of (4.89). -/
def truncatedHeatSq {d : ℕ} (r T : ℝ) (f : Vec d → Vec d) : ℝ :=
  ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (f x)

/-- The left-hand side of (4.91) for the basis `W` of `V_r^δ`:
`sup_{u ∈ A₁(Φ_r)} inf_{w ∈ V_r^δ} ‖∇u − ∇w‖_{L²(Φ_r^δ)}
  + sup_{w ∈ V_r^δ(Φ_r^δ)} inf_{u ∈ A₁} ‖∇u − ∇w‖_{L²(Φ_r^δ)}`.
Reading 6 of the statement batch (qa-289b): `A₁(Φ_r)` is the unit ball for the full heat-kernel
norm `∫_{ℝ^d} Φ_r |∇u|²` (a lintegral), as printed; `V_r^δ(Φ_r^δ)` is the unit ball for the
truncated seminorm `truncatedHeatSq`. -/
def localizationDistance491 {d : ℕ} {Λ : ℝ} {a : CoefficientField d Λ} {T S σ θ C₀ : ℝ}
    (W : LocalizedBasis a 0 T S σ θ C₀) (r : ℝ) : ℝ≥0∞ :=
  (⨆ (u : HarmonicA1 a)
      (_ : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (u.grad x)) ≤ 1), ⨅ c : Vec d,
      ENNReal.ofReal
        (Real.sqrt (truncatedHeatSq r T fun x => u.grad x - localizedGradient W c x))) +
  (⨆ (c : Vec d) (_ : truncatedHeatSq r T (localizedGradient W c) ≤ 1), ⨅ u : HarmonicA1 a,
      ENNReal.ofReal (Real.sqrt (truncatedHeatSq r T fun x => u.grad x - localizedGradient W c x)))

variable {d : ℕ} {T r : ℝ}

private theorem euclideanSq_nonneg_s6 (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem heatKernel_nonneg_s6 (r : ℝ) (x : Vec d) : 0 ≤ heatKernel 0 r x := by
  unfold heatKernel euclideanHeatKernel
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- **`A₁(Φ_r) ⊆ A₁(Φ_r^δ)`**: the truncated seminorm `‖f‖²_{L²(Φ_r^δ)} = ∫_{B_T} Φ_r |f|²` is at
most the full heat-kernel integral `∫_{ℝ^d} Φ_r |f|²` (the integrand is nonnegative), so the unit
ball of the printed class `A₁(Φ_r)` lies in the truncated unit ball. -/
theorem truncatedHeatSq_le_one {f : Vec d → Vec d}
    (hf : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (f x)) ≤ 1) :
    truncatedHeatSq r T f ≤ 1 := by
  have hnn : ∀ x, 0 ≤ heatKernel 0 r x * euclideanSq (f x) := fun x =>
    mul_nonneg (heatKernel_nonneg_s6 r x) (euclideanSq_nonneg_s6 _)
  refine ENNReal.ofReal_le_one.mp ?_
  unfold truncatedHeatSq
  calc ENNReal.ofReal (∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (f x))
      ≤ ‖∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (f x)‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x in ball (0 : Vec d) T, ‖heatKernel 0 r x * euclideanSq (f x)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x in ball (0 : Vec d) T, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (f x)) :=
        lintegral_congr fun x => Real.enorm_of_nonneg (hnn x)
    _ ≤ ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (f x)) :=
        setLIntegral_le_lintegral _ _
    _ ≤ 1 := hf

/-- The `ℓ²`-product of `d` copies of `L²(B_T)`. -/
abbrev GradL2 (d : ℕ) (T : ℝ) : Type :=
  PiLp 2 fun _ : Fin d => Lp ℝ 2 (ballMeasure (0 : Vec d) T)

/-- The rescaled gradient tuple `√Φ_r g` in `GradL2`, whose norm is `‖g‖_{L²(Φ_r^δ)}`
(`norm_heatTuple_sq`). -/
def heatTuple (hr : r ≠ 0) (g : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T)) : GradL2 d T :=
  WithLp.toLp 2 fun k => scaleLp hr (g k)

theorem heatTuple_apply (hr : r ≠ 0) (g : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T))
    (k : Fin d) : heatTuple hr g k = scaleLp hr (g k) := rfl

theorem heatTuple_sub (hr : r ≠ 0) (g h : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T)) :
    heatTuple hr (g - h) = heatTuple hr g - heatTuple hr h := by
  ext1 k
  have e : g k - h k = g k + (-1 : ℝ) • h k := by rw [neg_one_smul, sub_eq_add_neg]
  rw [PiLp.sub_apply, heatTuple_apply, heatTuple_apply, heatTuple_apply, Pi.sub_apply, e,
    scaleLp_add, scaleLp_smul, neg_one_smul, ← sub_eq_add_neg]

theorem heatTuple_pairCombination (hr : r ≠ 0) (F : Fin d → PairSpace d (0 : Vec d) T)
    (c : Vec d) :
    heatTuple hr (pairCombination F c) = ∑ i, c i • heatTuple hr (F i).2 := by
  ext1 k
  have h := congrFun (scaleLp_pairCombination hr F c) k
  rw [heatTuple_apply, h, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- `‖√Φ_r g‖² = ‖f‖²_{L²(Φ_r^δ)}` when `g` is the `L²(B_T)` class of `f`. -/
theorem norm_heatTuple_sq (hr : r ≠ 0) {f : Vec d → Vec d}
    {g : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T)}
    (hg : ∀ k, (g k : Vec d → ℝ) =ᵐ[ballMeasure 0 T] fun x => f x k) :
    ‖heatTuple hr g‖ ^ 2 = truncatedHeatSq r T f := by
  have hk : ∀ k, (fun x => scaleLp hr (g k) x ^ 2) =ᵐ[ballMeasure 0 T]
      fun x => heatKernel 0 r x * f x k ^ 2 := fun k => by
    filter_upwards [scaleLp_ae hr (g k), hg k] with x h1 h2
    rw [h1, h2, mul_pow, sq (sqrtHeat 0 r x), sqrtHeat_mul_self hr]
  have hint : ∀ k, Integrable (fun x => heatKernel 0 r x * f x k ^ 2) (ballMeasure 0 T) :=
    fun k => (Lp.memLp (scaleLp hr (g k))).integrable_sq.congr (hk k)
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [heatTuple_apply]
  rw [Finset.sum_congr rfl fun k _ => (norm_sq_eq_integral _).trans (integral_congr_ae (hk k)),
    ← integral_finsetSum _ fun k _ => hint k]
  unfold truncatedHeatSq
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [euclideanSq, dot, Finset.mul_sum, sq]

theorem sqrt_truncatedHeatSq_eq (hr : r ≠ 0) {f : Vec d → Vec d}
    {g : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T)}
    (hg : ∀ k, (g k : Vec d → ℝ) =ᵐ[ballMeasure 0 T] fun x => f x k) :
    Real.sqrt (truncatedHeatSq r T f) = ‖heatTuple hr g‖ := by
  rw [← norm_heatTuple_sq hr hg, Real.sqrt_sq (norm_nonneg _)]

theorem HarmonicA1.ballGrad_ae {Λ : ℝ} {a : CoefficientField d Λ} (u : HarmonicA1 a) (k : Fin d) :
    (u.ballGrad 0 T k : Vec d → ℝ) =ᵐ[ballMeasure 0 T] fun x => u.grad x k :=
  (u.memLp_grad_ball k).coeFn_toLp

theorem pairCombination_ae {Λ : ℝ} {a : CoefficientField d Λ} {S σ θ C : ℝ}
    (W : LocalizedBasis a 0 T S σ θ C) (c : Vec d) (k : Fin d) :
    (pairCombination (fun i => (W.coordinate i).toPair) c k : Vec d → ℝ) =ᵐ[ballMeasure 0 T]
      fun x => localizedGradient W c x k := by
  have h1 := ae_coeFn_sum_smul (μ := ballMeasure (0 : Vec d) T) Finset.univ c
    (fun i => (W.coordinate i).toPair.2 k)
  have h2 := ae_all_iff.2 fun i => (W.coordinate i).toPair_snd_ae k
  filter_upwards [h1, h2] with x hx1 hx2
  rw [pairCombination, hx1]
  simp only [localizedGradient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hx2 i]

/-- **Step 6 of the proof of Lemma 4.21** (AKM 10461-10473), deterministic: if the rescaled
gradients of `A₁` are exactly the combinations of columns `G_i` (`G_i` = the rescaled gradient of
`u_i = T(w_i)`, and `dim(A₁/ℝ) = d` by (4.88)), the columns satisfy the lower bound
`μ ∑ |c_i| ≤ ‖∑ c_i G_i‖` (`T` within `h` of an isometry), and (4.102) holds for each basis
vector in the form `‖∇w_i − ∇u_i‖_{L²(Φ_r^δ)} ≤ ρ ≤ μ/2`, then the left-hand side of (4.91) is at
most `4ρ/μ`: `2ρ/μ` for each of its two terms. -/
theorem localizationDistance491_le_of_matched {Λ : ℝ} {a : CoefficientField d Λ} (hr : r ≠ 0)
    {S σ θ C₀ : ℝ} (W : LocalizedBasis a 0 T S σ θ C₀) (G : Fin d → GradL2 d T) {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ μ / 2)
    (hspan : ∀ u : HarmonicA1 a, ∃ c : Vec d, heatTuple hr (u.ballGrad 0 T) = ∑ i, c i • G i)
    (hmem : ∀ c : Vec d, ∃ u : HarmonicA1 a, heatTuple hr (u.ballGrad 0 T) = ∑ i, c i • G i)
    (hclose : ∀ i, ‖heatTuple hr (W.coordinate i).toPair.2 - G i‖ ≤ ρ)
    (hlow : ∀ c : Vec d, μ * ∑ i, |c i| ≤ ‖∑ i, c i • G i‖) :
    localizationDistance491 W r ≤ ENNReal.ofReal (4 * ρ / μ) := by
  set F : Fin d → PairSpace d (0 : Vec d) T := fun i => (W.coordinate i).toPair with hF
  have h := directedDistances_of_matched (L := 1)
    (Set.range fun u : HarmonicA1 a => heatTuple hr (u.ballGrad 0 T))
    (fun i => heatTuple hr (F i).2) G hμ hρ0 hρ (by rintro _ ⟨u, rfl⟩; exact hspan u)
    (fun c => by obtain ⟨u, hu⟩ := hmem c; exact ⟨u, hu⟩) hclose hlow
  -- the difference `∇u − ∇(∑ c_i w_i)` in `GradL2`
  have hdiff : ∀ (u : HarmonicA1 a) (c : Vec d),
      Real.sqrt (truncatedHeatSq r T fun x => u.grad x - localizedGradient W c x) =
        ‖heatTuple hr (u.ballGrad 0 T) - ∑ i, c i • heatTuple hr (F i).2‖ := by
    intro u c
    rw [← heatTuple_pairCombination, ← heatTuple_sub]
    refine sqrt_truncatedHeatSq_eq hr fun k => ?_
    filter_upwards [Lp.coeFn_sub (u.ballGrad 0 T k) (pairCombination F c k), u.ballGrad_ae k,
      pairCombination_ae W c k] with x h1 h2 h3
    rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have hu1 : ∀ u : HarmonicA1 a,
      ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (u.grad x)) ≤ 1 →
      ‖heatTuple hr (u.ballGrad 0 T)‖ ≤ 1 := fun u hu => by
    rw [← sqrt_truncatedHeatSq_eq hr u.ballGrad_ae]
    exact Real.sqrt_le_one.mpr (truncatedHeatSq_le_one hu)
  have hc1 : ∀ c : Vec d, truncatedHeatSq r T (localizedGradient W c) ≤ 1 →
      ‖∑ i, c i • heatTuple hr (F i).2‖ ≤ 1 := fun c hc => by
    rw [← heatTuple_pairCombination, ← sqrt_truncatedHeatSq_eq hr (pairCombination_ae W c)]
    exact Real.sqrt_le_one.mpr hc
  have hhalf : ENNReal.ofReal (4 * ρ / μ) =
      ENNReal.ofReal (2 * 1 * ρ / μ) + ENNReal.ofReal (2 * 1 * ρ / μ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [localizationDistance491, hhalf]
  refine add_le_add (iSup₂_le fun u hu => ?_) (iSup₂_le fun c hc => ?_)
  · obtain ⟨c, hc⟩ := h.1 _ ⟨u, rfl⟩ (hu1 u hu)
    refine iInf_le_of_le c (ENNReal.ofReal_le_ofReal ?_)
    rw [hdiff]
    exact hc
  · obtain ⟨x, ⟨u, rfl⟩, hx⟩ := h.2 c (hc1 c hc)
    refine iInf_le_of_le u (ENNReal.ofReal_le_ofReal ?_)
    rw [hdiff, norm_sub_rev]
    exact hx

/-! ## The cap of (4.91), and Step 6 without the smallness condition -/

private theorem euclideanSq_neg_s6 (v : Vec d) : euclideanSq (-v) = euclideanSq v := by
  simp only [euclideanSq, dot, Pi.neg_apply, neg_mul_neg]

theorem localizedGradient_zero {Λ : ℝ} {a : CoefficientField d Λ} {S σ θ C : ℝ}
    (W : LocalizedBasis a 0 T S σ θ C) : localizedGradient W 0 = fun _ => 0 := by
  funext x
  simp [localizedGradient]

/-- **The left-hand side of (4.91) is at most `2`**: in each term the infimum is at most the
value at `w = 0`, resp. `u = 0`, which is the norm of an element of the unit ball. -/
theorem localizationDistance491_le_two {Λ : ℝ} {a : CoefficientField d Λ} {S σ θ C₀ : ℝ}
    (W : LocalizedBasis a 0 T S σ θ C₀) (r : ℝ) : localizationDistance491 W r ≤ 2 := by
  rw [localizationDistance491, show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
  refine add_le_add (iSup₂_le fun u hu => ?_) (iSup₂_le fun c hc => ?_)
  · refine iInf_le_of_le 0 ?_
    rw [localizedGradient_zero]
    simp only [sub_zero]
    exact ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr (truncatedHeatSq_le_one hu))
  · refine iInf_le_of_le (zeroHarmonicA1' a) ?_
    have he : (fun x => (zeroHarmonicA1' a).grad x - localizedGradient W c x) =
        fun x => -localizedGradient W c x := by
      funext x
      simp [zeroHarmonicA1']
    rw [he]
    unfold truncatedHeatSq at hc ⊢
    simp only [euclideanSq_neg_s6]
    exact ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr hc)

/-- **Step 6 without the condition `ρ ≤ μ/2`**: for `ρ > μ/2` the cap `2 < 4ρ/μ` applies. -/
theorem localizationDistance491_le_of_matched' {Λ : ℝ} {a : CoefficientField d Λ} (hr : r ≠ 0)
    {S σ θ C₀ : ℝ} (W : LocalizedBasis a 0 T S σ θ C₀) (G : Fin d → GradL2 d T) {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ0 : 0 ≤ ρ)
    (hspan : ∀ u : HarmonicA1 a, ∃ c : Vec d, heatTuple hr (u.ballGrad 0 T) = ∑ i, c i • G i)
    (hmem : ∀ c : Vec d, ∃ u : HarmonicA1 a, heatTuple hr (u.ballGrad 0 T) = ∑ i, c i • G i)
    (hclose : ∀ i, ‖heatTuple hr (W.coordinate i).toPair.2 - G i‖ ≤ ρ)
    (hlow : ∀ c : Vec d, μ * ∑ i, |c i| ≤ ‖∑ i, c i • G i‖) :
    localizationDistance491 W r ≤ ENNReal.ofReal (4 * ρ / μ) := by
  by_cases hρ : ρ ≤ μ / 2
  · exact localizationDistance491_le_of_matched hr W G hμ hρ0 hρ hspan hmem hclose hlow
  · refine (localizationDistance491_le_two W r).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hμ]
    linarith

/-! ## (4.102) for one basis vector in the norm of `GradL2` -/

/-- `‖f‖²_{L²(Φ_r^δ)}` is at most the lower integral on the left of (4.102)
(`estimate_4_102_det`). -/
theorem ofReal_truncatedHeatSq_le (hr : r ≠ 0) (f : Vec d → Vec d) :
    ENNReal.ofReal (truncatedHeatSq r T f) ≤
      ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x) *
        (ball (0 : Vec d) T).indicator (fun x => ENNReal.ofReal (euclideanSq (f x))) x := by
  have hnn : ∀ x, 0 ≤ heatKernel 0 r x * euclideanSq (f x) := fun x =>
    mul_nonneg (heatKernel_pos_of_ne 0 hr x).le (euclideanSq_nonneg_s6 _)
  unfold truncatedHeatSq
  calc ENNReal.ofReal (∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (f x))
      ≤ ‖∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (f x)‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x in ball (0 : Vec d) T, ‖heatKernel 0 r x * euclideanSq (f x)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x in ball (0 : Vec d) T,
          ENNReal.ofReal (heatKernel 0 r x) * ENNReal.ofReal (euclideanSq (f x)) := by
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_of_nonneg (hnn x), ENNReal.ofReal_mul (heatKernel_pos_of_ne 0 hr x).le]
    _ = _ := by
        rw [← lintegral_indicator (measurableSet_ball' 0 T)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ ball (0 : Vec d) T
        · simp only [Set.indicator_of_mem hx]
        · simp only [Set.indicator_of_notMem hx, mul_zero]

/-- **(4.102) for one basis vector, in `GradL2`**: if the left side of `estimate_4_102_det` for
`F = |∇w − ∇u|²` is at most `Q`, then `‖√Φ_r ∇w − √Φ_r ∇u‖ ≤ Q^{1/2}`. -/
theorem norm_heatTuple_sub_le {Λ : ℝ} {a : CoefficientField d Λ} (hr : r ≠ 0)
    (w : LocalHarmonic a 0 T) (u : HarmonicA1 a) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x) * (ball (0 : Vec d) T).indicator
        (fun x => ENNReal.ofReal (euclideanSq (w.grad x - u.grad x))) x ≤ ENNReal.ofReal Q) :
    ‖heatTuple hr w.toPair.2 - heatTuple hr (u.ballGrad 0 T)‖ ≤ Real.sqrt Q := by
  rw [← heatTuple_sub, ← sqrt_truncatedHeatSq_eq hr (f := fun x => w.grad x - u.grad x)]
  · exact Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff hQ0).1
      ((ofReal_truncatedHeatSq_le hr _).trans hQ))
  · intro k
    filter_upwards [Lp.coeFn_sub (w.toPair.2 k) (u.ballGrad 0 T k), w.toPair_snd_ae k,
      u.ballGrad_ae k] with x h1 h2 h3
    rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]

/-! ## The `O_s` bookkeeping of the conclusion -/

/-- **The conclusion in `O_s` form** (with the minimal scale of (4.24)): if `D ≤ 2` always,
`D ≤ Z` on the event `X ≤ r`, `0 ≤ Z ≤ O_s(C_Z r^{-γ})` and `0 ≤ X ≤ O_{γs}(C_X)`, then
`D ≤ Y` almost surely for some `Y ≤ O_s(2^{1/s} max(2 C_X^γ, C_Z) r^{-γ})`: below the scale,
`D ≤ 2 · 1{r ≤ X} ≤ 2 (X/r)^γ`. -/
theorem exists_osBound_of_cap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ≥0∞} {X Z : Ω → ℝ} {s γ r CX CZ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hX : OsBound P X (γ * s) CX) (hX0 : ∀ ω, 0 ≤ X ω) (hZ : OsBound P Z s (CZ * r ^ (-γ)))
    (hcap : ∀ ω, D ω ≤ 2) (hgood : ∀ᵐ ω ∂P, X ω ≤ r → D ω ≤ ENNReal.ofReal (Z ω)) :
    ∃ Y : Ω → ℝ, OsBound P Y s ((2 : ℝ) ^ s⁻¹ * max (2 * CX ^ γ) CZ * r ^ (-γ)) ∧
      ∀ᵐ ω ∂P, D ω ≤ ENNReal.ofReal (Y ω) := by
  have hCX : 0 < CX := hX.scale_pos
  have hI := hX.indicator_le_of hX0 hr hγ
  rw [mul_div_cancel_left₀ s hγ.ne'] at hI
  have hI2 := hI.const_mul two_pos
  have hmax := osBound_max hI2 hZ
  have hscale : (2 : ℝ) ^ s⁻¹ * max (2 * (CX / r) ^ γ) (CZ * r ^ (-γ)) =
      (2 : ℝ) ^ s⁻¹ * max (2 * CX ^ γ) CZ * r ^ (-γ) := by
    rw [Real.div_rpow hCX.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le, ← mul_assoc,
      ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hr.le _), mul_assoc]
  rw [hscale] at hmax
  refine ⟨_, hmax, ?_⟩
  filter_upwards [hgood] with ω hω
  by_cases hXr : X ω ≤ r
  · exact (hω hXr).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · have hm : r ≤ X ω := (not_le.mp hXr).le
    refine (hcap ω).trans ?_
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rw [Set.indicator_of_mem (show ω ∈ {ω | r ≤ X ω} from hm), mul_one]
    norm_num

end QSH
