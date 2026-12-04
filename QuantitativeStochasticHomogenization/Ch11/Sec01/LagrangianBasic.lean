import QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QuantitativeStochasticHomogenization.Ch11.Sec01.MidpointConvexity

/-!
# Basic consequences of the standing assumptions of Chapter 11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.1.

For a Lagrangian `L ∈ Ω`, the two-sided midpoint bound (11.10) and the growth bound (11.11) give,
via `differentiable_of_midpoint_bounds` and its companions, that `L(·, x)` is differentiable, that
its gradient satisfies the strong monotonicity (11.6) and the Lipschitz bound (11.7), and that
`L` admits the first-order lower and upper bounds with the quadratic terms `½|p₂ - p₁|²` and
`(Λ/2)|p₂ - p₁|²`. We then prove that the flux `a(p, x) = D_p L(p, x)` is jointly Borel
measurable, that (11.8) holds for almost every `x` simultaneously for all `p`, that the flux of
an `L²` gradient is square integrable on sets of finite measure, and that the translations
`T_y` of (11.12) are measurable for the σ-algebra `F`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace Lagrangian

private lemma euclideanNorm_eq_toLp (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanNorm, euclideanSq, dot, sq]

private lemma euclideanNorm_add_le_aux (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  simp only [euclideanNorm_eq_toLp]
  exact norm_add_le _ _

private lemma euclideanNorm_zero_aux : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private lemma euclideanNorm_nonneg_aux (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private lemma euclideanNorm_sq_aux (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

private lemma euclideanNorm_le_sqrt_mul_norm (x : Vec d) :
    euclideanNorm x ≤ Real.sqrt d * ‖x‖ := by
  rw [euclideanNorm]
  have h : euclideanSq x ≤ (Real.sqrt d * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc euclideanSq x = ∑ i, x i * x i := rfl
      _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
      _ = d * ‖x‖ ^ 2 := by simp
  exact Real.sqrt_le_iff.2 ⟨by positivity, h⟩

private lemma abs_growth_bound (L : Lagrangian d Λ K) (x : Vec d) (R : ℝ) (p : Vec d)
    (hp : euclideanNorm p ≤ R) : L.toFun p x ≤ |Λ| / 2 * R ^ 2 + |K| * R := by
  have h0 : 0 ≤ euclideanNorm p := euclideanNorm_nonneg_aux p
  have hR : 0 ≤ R := h0.trans hp
  have h2 : euclideanNorm p ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hp 2
  have := L.growth_upper p x
  rw [← euclideanNorm_sq_aux] at this
  have e1 : Λ / 2 * euclideanNorm p ^ 2 ≤ |Λ| / 2 * R ^ 2 :=
    calc Λ / 2 * euclideanNorm p ^ 2 ≤ |Λ| / 2 * euclideanNorm p ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Λ]) (by positivity)
      _ ≤ |Λ| / 2 * R ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : K * euclideanNorm p ≤ |K| * R :=
    calc K * euclideanNorm p ≤ |K| * euclideanNorm p :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * R := mul_le_mul_of_nonneg_left hp (abs_nonneg K)
  linarith

private lemma hbdd (L : Lagrangian d Λ K) (x : Vec d) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → L.toFun p x ≤ M :=
  fun R => ⟨_, fun p hp => abs_growth_bound L x R p hp⟩

/-- `L(·, x)` is differentiable, by (11.10). -/
theorem differentiable (L : Lagrangian d Λ K) (x : Vec d) :
    Differentiable ℝ (fun q => L.toFun q x) :=
  differentiable_of_midpoint_bounds (fun p₁ p₂ => L.quarter_le_midpoint p₁ p₂ x)
    (fun p₁ p₂ => L.midpoint_le p₁ p₂ x) (hbdd L x)

/-- Lower first-order bound: `L(p₁, x) + D_p L(p₁, x)·(p₂ - p₁) + ½|p₂ - p₁|² ≤ L(p₂, x)`. -/
theorem add_dot_flux_add_le (L : Lagrangian d Λ K) (p₁ p₂ x : Vec d) :
    L.toFun p₁ x + dot (L.flux p₁ x) (p₂ - p₁) + (1 / 2 : ℝ) * euclideanSq (p₂ - p₁) ≤
      L.toFun p₂ x :=
  add_dot_gradient_add_le_of_midpoint_bounds (fun p₁ p₂ => L.quarter_le_midpoint p₁ p₂ x)
    (fun p₁ p₂ => L.midpoint_le p₁ p₂ x) (hbdd L x) p₁ p₂

/-- Upper first-order bound:
`L(p₂, x) ≤ L(p₁, x) + D_p L(p₁, x)·(p₂ - p₁) + (Λ/2)|p₂ - p₁|²`. -/
theorem le_add_dot_flux_add (L : Lagrangian d Λ K) (p₁ p₂ x : Vec d) :
    L.toFun p₂ x ≤
      L.toFun p₁ x + dot (L.flux p₁ x) (p₂ - p₁) + Λ / 2 * euclideanSq (p₂ - p₁) :=
  le_add_dot_gradient_add_of_midpoint_bounds (fun p₁ p₂ => L.quarter_le_midpoint p₁ p₂ x)
    (fun p₁ p₂ => L.midpoint_le p₁ p₂ x) (hbdd L x) p₁ p₂

/-- Strong monotonicity (11.6) of the flux:
`|p₁ - p₂|² ≤ (D_p L(p₁, x) - D_p L(p₂, x))·(p₁ - p₂)`. -/
theorem euclideanSq_le_dot_flux_sub (L : Lagrangian d Λ K) (p₁ p₂ x : Vec d) :
    euclideanSq (p₁ - p₂) ≤ dot (L.flux p₁ x - L.flux p₂ x) (p₁ - p₂) :=
  euclideanSq_le_dot_gradient_sub_of_midpoint_bounds
    (fun p₁ p₂ => L.quarter_le_midpoint p₁ p₂ x) (fun p₁ p₂ => L.midpoint_le p₁ p₂ x)
    (hbdd L x) p₁ p₂

/-- Lipschitz bound (11.7) of the flux: `|D_p L(p₁, x) - D_p L(p₂, x)| ≤ Λ |p₁ - p₂|`. -/
theorem euclideanNorm_flux_sub_le (L : Lagrangian d Λ K) (p₁ p₂ x : Vec d) :
    euclideanNorm (L.flux p₁ x - L.flux p₂ x) ≤ Λ * euclideanNorm (p₁ - p₂) :=
  euclideanNorm_gradient_sub_le_of_midpoint_bounds
    (fun p₁ p₂ => L.quarter_le_midpoint p₁ p₂ x) (fun p₁ p₂ => L.midpoint_le p₁ p₂ x)
    (hbdd L x) p₁ p₂

/-- The flux is jointly Borel measurable. -/
theorem measurable_flux (L : Lagrangian d Λ K) :
    Measurable (fun z : Vec d × Vec d => L.flux z.1 z.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  let q : ℕ → Vec d × Vec d → ℝ := fun n z =>
    ((n : ℝ) + 1) * (L.toFun (z.1 + (1 / ((n : ℝ) + 1)) • unitVector i) z.2 - L.toFun z.1 z.2)
  have hq : ∀ n, Measurable (q n) := fun n => by
    refine (Measurable.const_mul ?_ _)
    refine Measurable.sub ?_ ?_
    · exact L.measurable.comp
        ((measurable_fst.add_const _).prodMk measurable_snd)
    · exact L.measurable.comp (measurable_fst.prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.2 fun z => ?_)
  have hd : DifferentiableAt ℝ (fun p => L.toFun p z.2) z.1 := L.differentiable z.2 z.1
  have hline : HasDerivAt (fun t : ℝ => L.toFun (z.1 + t • unitVector i) z.2)
      (fderiv ℝ (fun p => L.toFun p z.2) z.1 (unitVector i)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z.1 + t • unitVector i) (unitVector i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add z.1
    have h2 : HasFDerivAt (fun p => L.toFun p z.2) (fderiv ℝ (fun p => L.toFun p z.2) z.1)
        (z.1 + (0 : ℝ) • unitVector i) := by
      simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hs := hline.tendsto_slope_zero
  have hn : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  have := hs.comp hn
  refine this.congr fun n => ?_
  simp only [Function.comp, q, smul_eq_mul, zero_add, one_div, inv_inv]
  simp

private lemma norm_le_euclideanNorm_aux (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg_aux x)).2 fun i => ?_
  rw [euclideanNorm_eq_toLp]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- A bound on the flux holding for almost every `x` simultaneously for every `p`:
(11.8) combined with the Lipschitz bound (11.7). -/
theorem ae_euclideanNorm_flux_le (L : Lagrangian d Λ K) :
    ∀ᵐ x : Vec d, ∀ p : Vec d, euclideanNorm (L.flux p x) ≤ K + Λ * euclideanNorm p := by
  filter_upwards [L.flux_le 0] with x hx p
  have h1 := L.euclideanNorm_flux_sub_le p 0 x
  have h2 := euclideanNorm_add_le_aux (L.flux 0 x) (L.flux p x - L.flux 0 x)
  rw [add_sub_cancel] at h2
  rw [sub_zero] at h1
  rw [euclideanNorm_zero_aux, mul_zero] at hx
  have h3 : euclideanNorm (L.flux p x) ≤ euclideanNorm (L.flux 0 x) +
      euclideanNorm (L.flux p x - L.flux 0 x) := by
    simpa [add_comm] using euclideanNorm_add_le_aux (L.flux p x - L.flux 0 x) (L.flux 0 x)
  simp only [Lagrangian.flux] at *
  linarith

/-- Square integrability of the flux of an `L²` gradient on a set of finite measure. -/
theorem memLp_flux_comp (L : Lagrangian d Λ K) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => L.flux (G x) x) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.2 hU⟩
  have hmeas : AEStronglyMeasurable (fun x => L.flux (G x) x) (volume.restrict U) :=
    (L.measurable_flux.comp_aemeasurable
      (hG.aemeasurable.prodMk aemeasurable_id)).aestronglyMeasurable
  have hg : MemLp (fun x => |K| + |Λ| * Real.sqrt d * ‖G x‖) 2 (volume.restrict U) :=
    by
      have h1 : MemLp (fun _ : Vec d => |K|) 2 (volume.restrict U) := memLp_const _
      have h2 : MemLp (fun x => (|Λ| * Real.sqrt d) * ‖G x‖) 2 (volume.restrict U) :=
        hG.norm.const_mul _
      exact h1.add h2
  refine hg.mono' hmeas ?_
  filter_upwards [ae_restrict_of_ae L.ae_euclideanNorm_flux_le] with x hx
  have h1 := hx (G x)
  have h2 := euclideanNorm_le_sqrt_mul_norm (G x)
  have h3 : Λ * euclideanNorm (G x) ≤ |Λ| * (Real.sqrt d * ‖G x‖) :=
    (mul_le_mul_of_nonneg_right (le_abs_self Λ) (euclideanNorm_nonneg_aux _)).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg Λ))
  calc ‖L.flux (G x) x‖ ≤ euclideanNorm (L.flux (G x) x) := norm_le_euclideanNorm_aux _
    _ ≤ |K| + |Λ| * Real.sqrt d * ‖G x‖ := by
        have := le_abs_self K
        rw [mul_assoc]
        linarith

/-- The translations `T_y` of (11.12) are measurable for the σ-algebra `F`, so that the
stationarity in `LagrangianLawHypotheses` is a statement about the image law. -/
theorem measurable_translate (y : Vec d) :
    Measurable (Lagrangian.translate (d := d) (Λ := Λ) (K := K) y) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceLagrangian, MeasurableSpace.comap_iSup]
  refine iSup_le fun φ => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun p => ?_
  rw [MeasurableSpace.comap_comp]
  let φ' : SmoothCompactTest d :=
    { toFun := fun x => φ (x - y)
      smooth := φ.smooth.comp (contDiff_id.sub contDiff_const)
      compact := φ.compact.comp_homeomorph (Homeomorph.subRight y) }
  have key : ((fun L : Lagrangian d Λ K => L.testIntegral φ p) ∘ Lagrangian.translate y) =
      fun L : Lagrangian d Λ K => L.testIntegral φ' p := by
    funext L
    simp only [Function.comp, testIntegral, Lagrangian.translate]
    have h := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun x => L.toFun p x * φ' x) y
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [φ']
  rw [key]
  exact le_iSup_of_le φ' (le_iSup_of_le p le_rfl)

end Lagrangian

end QSH
