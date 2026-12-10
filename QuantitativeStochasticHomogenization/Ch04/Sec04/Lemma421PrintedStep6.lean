import QuantitativeStochasticHomogenization.Ch04.Sec04.MatchedColumnDistances

/-!
# Lemma 4.21, Step 6: the conclusion (4.91) from matched columns in `L²(Φ_r^δ)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.21, Step 6 (AKM 10461-10473): "Let `T : V_r^δ/ℝ → A₁/ℝ` be the linear mapping for which
`T(w_j) = u_j` ... By linearity, we deduce from (4.102) ... This gives us an estimate for the
second term on the left of (4.91). Since by (4.88), ... `dim(V_r^δ/ℝ) = dim(A₁/ℝ) = d`, we deduce
that `T` is within `O_s(C r^{−γ})` of an isometry. ... its inverse is within `O(h)` of an isometry
as well ... This observation yields the estimate for the first term on the left of (4.91)."

Defined here, verbatim from the approved statement batch qa-289: `truncatedHeatSq`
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
`sup_{u ∈ A₁(Φ_r^δ)} inf_{w ∈ V_r^δ} ‖∇u − ∇w‖_{L²(Φ_r^δ)}
  + sup_{w ∈ V_r^δ(Φ_r^δ)} inf_{u ∈ A₁} ‖∇u − ∇w‖_{L²(Φ_r^δ)}`. -/
def localizationDistance491 {d : ℕ} {Λ : ℝ} {a : CoefficientField d Λ} {T S σ θ C₀ : ℝ}
    (W : LocalizedBasis a 0 T S σ θ C₀) (r : ℝ) : ℝ≥0∞ :=
  (⨆ (u : HarmonicA1 a) (_ : truncatedHeatSq r T u.grad ≤ 1), ⨅ c : Vec d,
      ENNReal.ofReal (Real.sqrt (truncatedHeatSq r T fun x => u.grad x - localizedGradient W c x))) +
  (⨆ (c : Vec d) (_ : truncatedHeatSq r T (localizedGradient W c) ≤ 1), ⨅ u : HarmonicA1 a,
      ENNReal.ofReal (Real.sqrt (truncatedHeatSq r T fun x => u.grad x - localizedGradient W c x)))

variable {d : ℕ} {T r : ℝ}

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
  have hu1 : ∀ u : HarmonicA1 a, truncatedHeatSq r T u.grad ≤ 1 →
      ‖heatTuple hr (u.ballGrad 0 T)‖ ≤ 1 := fun u hu => by
    rw [← sqrt_truncatedHeatSq_eq hr u.ballGrad_ae]
    exact Real.sqrt_le_one.mpr hu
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

end QSH
