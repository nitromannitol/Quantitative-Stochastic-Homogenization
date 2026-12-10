import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532HeatPart
import QuantitativeStochasticHomogenization.Ch05.Sec05.ApproximationInLaw

/-!
# Theorem 5.32: test fields of nonzero mean, (5.144)-(5.145)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, the end of the proof of Theorem 5.32 (AKM 15125-15176). For `F ∈ C_c^∞(ℝᵈ; ℝᵈ)`
the book sets `F_m = F − Φ_m ∫ F` (5.144), which has mean zero and Gaussian tails, applies the
zero-mean argument to `F_m`, and passes to the limit `m → ∞` by (5.145) and the approximation
theorem [26, Thm 3.2] (`tendstoInDistribution_of_approx`).

Filled gap (AKM 15134-15137, 'elementary to verify'): the arguments for `F_m = F − Φ_m∫F`,
verified by linearity: the compactly supported part by the `C_c^∞` chain, the heat-kernel part by
Theorem 4.1-type bounds (`Theorem532HeatPart.lean`).

The limit `Y_m → Y` as `m → ∞`: `P_ā F_m − P_ā F = P_ā(−Φ_m ∫ F)` almost everywhere, whose `L²`
norm is at most `‖Φ_m ∫ F‖₂ ≤ (4π m²)^{-d/4} |∫ F|` by (5.47); the white noise is continuous in
`L²` in probability (Chebyshev for the Gaussian `W(f) − W(g) = W(f − g)`).
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `limsup (u + v) ≤ limsup u + limsup v` in `[0, ∞]`, along any filter. -/
theorem limsup_add_le_ennreal {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    limsup (u + v) l ≤ limsup u l + limsup v l := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hlt => ?_
  have hu : limsup u l ≠ ⊤ := ne_top_of_le_ne_top hlt.ne le_self_add
  have hv : limsup v l ≠ ⊤ := ne_top_of_le_ne_top hlt.ne le_add_self
  have hδ2 : (0 : ℝ≥0∞) < (δ / 2 : ℝ≥0) := by simpa using hδ.ne'
  have h1 : ∀ᶠ i in l, u i < limsup u l + (δ / 2 : ℝ≥0) :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hδ2.ne')
  have h2 : ∀ᶠ i in l, v i < limsup v l + (δ / 2 : ℝ≥0) :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hδ2.ne')
  have h3 : limsup (u + v) l ≤ limsup u l + (δ / 2 : ℝ≥0) + (limsup v l + (δ / 2 : ℝ≥0)) :=
    limsup_le_of_le (by isBoundedDefault) ((h1.and h2).mono fun i hi =>
      (add_le_add hi.1.le hi.2.le))
  have e : limsup u l + (δ / 2 : ℝ≥0) + (limsup v l + (δ / 2 : ℝ≥0)) =
      limsup u l + limsup v l + (δ : ℝ≥0∞) := by
    rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]
  rwa [e] at h3

/-- `limsup ∑ⱼ uⱼ ≤ ∑ⱼ limsup uⱼ` in `[0, ∞]`, along any filter. -/
theorem limsup_sum_le_ennreal {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    (u : κ → ι → ℝ≥0∞) :
    limsup (fun i => ∑ j ∈ s, u j i) l ≤ ∑ j ∈ s, limsup (u j) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (limsup_add_le_ennreal (u j) fun i => ∑ j ∈ s, u j i).trans (add_le_add le_rfl ih)

/-- The Helmholtz projection only depends on the almost everywhere class of the gradient field. -/
theorem isHelmholtzProjection_congr_ae {a : Mat d} {f G G' : Vec d → Vec d}
    (h : WhiteNoise.IsHelmholtzProjection a f G) (hG : G =ᵐ[volume] G') :
    WhiteNoise.IsHelmholtzProjection a f G' := by
  obtain ⟨u, hu, hm, hdiv⟩ := h
  refine ⟨u, hasWeakGradient_congr_ae isOpen_univ hu EventuallyEq.rfl
    (by rwa [Measure.restrict_univ]), hm.ae_eq hG, ?_⟩
  have hG' : ∀ᵐ x ∂(volume : Measure (Vec d)),
      a.mulVec (G x) - f x = a.mulVec (G' x) - f x := by
    filter_upwards [hG] with x hx
    rw [hx]
  refine ⟨fun k => locallyIntegrableOn_congr_ae isOpen_univ (hdiv.1 k) ?_, hdiv.2.1,
    fun ψ hψ => ?_⟩
  · rw [Measure.restrict_univ]
    filter_upwards [hG'] with x hx
    rw [hx]
  · rw [← hdiv.2.2 ψ hψ, Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [hG'] with x hx
    rw [hx]

/-- `Φ_{0,m} ≤ (4π m²)^{-d/2}`. -/
theorem heatKernel_zero_le_peak {m : ℝ} (hm : 0 < m) (x : Vec d) :
    heatKernel (0 : Vec d) m x ≤ (4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold heatKernel euclideanHeatKernel
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  have := euclideanSq_nonneg_gt (x - 0)
  have : 0 < 4 * m ^ 2 := by positivity
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg (by assumption) this.le)

/-- `∫ |Φ_{0,m} v|² ≤ (4π m²)^{-d/2} |v|²`. -/
theorem integral_euclideanSq_heatKernel_smul_le {m : ℝ} (hm : 0 < m) (v : Vec d) :
    ∫ x, euclideanSq (heatKernel (0 : Vec d) m x • v) ≤
      (4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2) * euclideanSq v := by
  have hsq : ∀ x, euclideanSq (heatKernel (0 : Vec d) m x • v) =
      heatKernel (0 : Vec d) m x ^ 2 * euclideanSq v := fun x => by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi := integrable_heatKernel (0 : Vec d) hm
  have hpos : ∀ x, 0 ≤ heatKernel (0 : Vec d) m x := fun x =>
    (heatKernel_pos (0 : Vec d) hm x).le
  have hle : ∀ x, heatKernel (0 : Vec d) m x ^ 2 ≤
      (4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2) * heatKernel (0 : Vec d) m x := fun x => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (heatKernel_zero_le_peak hm x) (hpos x)
  have hi2 : Integrable fun x => heatKernel (0 : Vec d) m x ^ 2 :=
    (hi.const_mul ((4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2))).mono'
      (hi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hle x)
  simp_rw [hsq]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (euclideanSq_nonneg_gt v)
  calc ∫ x, heatKernel (0 : Vec d) m x ^ 2
      ≤ ∫ x, (4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2) * heatKernel (0 : Vec d) m x :=
        integral_mono hi2 (hi.const_mul _) hle
    _ = (4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2) := by
        rw [integral_const_mul, integral_heatKernel 0 hm, mul_one]

/-- `|⟨y, Q y⟩| ≤ ‖Q‖ |y|²` for the operator norm of `Q` on `ℝⁿ`. -/
theorem inner_toEuclideanLin_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, Matrix.toEuclideanLin Q y⟫ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)‖ * ‖y‖ ^ 2 := by
  calc ⟪y, Matrix.toEuclideanLin Q y⟫
      ≤ ‖y‖ * ‖Matrix.toEuclideanLin Q y‖ := real_inner_le_norm _ _
    _ = ‖y‖ * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q) y‖ := rfl
    _ ≤ ‖y‖ * (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- **The white noise is continuous in `L²`, in probability**: `W(f) − W(g) = W(f − g)` almost
surely is a centered Gaussian of variance `∫ (f − g)·Q(f − g) ≤ ‖Q‖ ∫ |f − g|²`, so by
Chebyshev `P[|W(f) − W(g)| ≥ ε] ≤ ‖Q‖ ∫ |f − g|² / ε²`. -/
theorem measure_le_abs_sub_isVectorWhiteNoise_le {Ω : Type*} [MeasurableSpace Ω]
    {Pw : Measure Ω} [IsProbabilityMeasure Pw] {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d n Pw Q W)
    (f g : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Vec d))) {ε : ℝ} (hε : 0 < ε) :
    Pw {o | ε ≤ |W f o - W g o|} ≤
      ENNReal.ofReal (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)‖ *
        (∫ x, ‖f x - g x‖ ^ 2) / ε ^ 2) := by
  set h : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Vec d)) := (-1 : ℝ) • g + f
  set q : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)‖
  have hq : 0 ≤ q := norm_nonneg _
  have hlin : W h =ᵐ[Pw] (-1 : ℝ) • W g + W f := hW.2.1 (-1) g f
  have hset : {o | ε ≤ |W f o - W g o|} =ᵐ[Pw] {o | ε ≤ |W h o|} := by
    filter_upwards [hlin] with o ho
    have : W h o = W f o - W g o := by
      rw [ho]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [this]
  have hh : (h : Vec d → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] fun x => f x - g x := by
    filter_upwards [Lp.coeFn_add ((-1 : ℝ) • g) f, Lp.coeFn_smul (-1 : ℝ) g] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, neg_one_smul, neg_add_eq_sub]
  have hint : ∫ x, ‖f x - g x‖ ^ 2 = ∫ x, ⟪h x, h x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hh] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  set v : ℝ≥0 := (∫ x, ⟪h x, Matrix.toEuclideanLin Q (h x)⟫).toNNReal
  have hv : (v : ℝ) ≤ q * ∫ x, ‖f x - g x‖ ^ 2 := by
    rw [hint, Real.coe_toNNReal']
    refine max_le ?_ (mul_nonneg hq (integral_nonneg fun x => real_inner_self_nonneg))
    by_cases hi : Integrable (fun x => ⟪h x, Matrix.toEuclideanLin Q (h x)⟫)
    · rw [← integral_const_mul]
      refine integral_mono hi ((L2.integrable_inner h h).const_mul q) fun x => ?_
      rw [real_inner_self_eq_norm_sq]
      exact inner_toEuclideanLin_le Q (h x)
    · rw [integral_undef hi]
      exact mul_nonneg hq (integral_nonneg fun x => real_inner_self_nonneg)
  rw [measure_congr hset]
  have hmeas : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const measurable_abs
  have hmap : Pw {o | ε ≤ |W h o|} =
      gaussianReal 0 v {x : ℝ | ε ≤ |x - ∫ y, y ∂gaussianReal 0 v|} := by
    rw [integral_id_gaussianReal, ← hW.2.2 h, Measure.map_apply (hW.1 h) (by simpa using hmeas)]
    simp
  rw [hmap]
  refine (meas_ge_le_variance_div_sq (memLp_id_gaussianReal 2) hε).trans ?_
  rw [variance_id_gaussianReal]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (by positivity))

/-- `∫ |L f − L g|² ≤ ‖L‖² ∫ |f − g|²` for `f, g ∈ L²`. -/
theorem integral_norm_compLp_sub_sq_le {n₁ n₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₂))
    (A B : Lp (EuclideanSpace ℝ (Fin n₁)) 2 (volume : Measure (Vec d))) :
    ∫ x, ‖L.compLp A x - L.compLp B x‖ ^ 2 ≤ ‖L‖ ^ 2 * ∫ x, ‖A x - B x‖ ^ 2 := by
  have hAB : Integrable (fun x => ‖A x - B x‖ ^ 2) := by
    refine (L2.integrable_inner (A - B) (A - B)).congr ?_
    filter_upwards [Lp.coeFn_sub A B] with x hx
    rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (hAB.const_mul _) ?_
  filter_upwards [L.coeFn_compLp A, L.coeFn_compLp B] with x h1 h2
  rw [h1, h2, ← map_sub, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

/-- **`P_ā F_m − P_ā F = P_ā(−Φ_m ∫ F)`** almost everywhere, by linearity of `F ↦ u_F` and the
uniqueness of the Helmholtz projection; with (5.47), `∫ |P_ā F_m − P_ā F|² ≤ ∫ |Φ_m ∫ F|² ≤
(4π m²)^{-d/2} |∫ F|²`. -/
theorem integral_euclideanSq_sub_helmholtz_meanPart_le (hd0 : 0 < d) {a : Mat d}
    (hsym : a.IsSymm) (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
    {F : Vec d → Vec d} (hF : HasGaussianTail F) {m : ℝ} (hm : 0 < m) {G G' : Vec d → Vec d}
    (hG : WhiteNoise.IsHelmholtzProjection a F G)
    (hG' : WhiteNoise.IsHelmholtzProjection a (fun x => F x - heatKernel 0 m x • ∫ y, F y) G') :
    ∫ x, euclideanSq (G' x - G x) ≤
      (4 * Real.pi * m ^ 2) ^ (-(d : ℝ) / 2) * euclideanSq (∫ y, F y) := by
  set v : Vec d := ∫ y, F y
  set N : Vec d → Vec d := fun x => -(heatKernel 0 m x • v) with hNdef
  have hN : HasGaussianTail N := (hasGaussianTail_heatKernel_smul hm v).neg
  have hFm : HasGaussianTail (fun x => F x - heatKernel 0 m x • v) :=
    hF.sub (hasGaussianTail_heatKernel_smul hm v)
  have hsplit : (fun x => F x - heatKernel 0 m x • v) = F + N := by
    funext x
    simp only [hNdef, Pi.add_apply, sub_eq_add_neg]
  have hu := constantCoefficientPotential_add_of_hasGaussianTail hd0 hsym ha hF hN
  have huF := contDiff_constantCoefficientPotential_of_hasGaussianTail hd0 hsym ha hF
  have huN := contDiff_constantCoefficientPotential_of_hasGaussianTail hd0 hsym ha hN
  have h1 := WhiteNoise.ae_eq_of_isHelmholtzProjection hd0 hsym ha hG
    (isHelmholtzProjection_gradient_constantCoefficientPotential_of_hasGaussianTail hd0 hsym ha hF)
  have h2 := WhiteNoise.ae_eq_of_isHelmholtzProjection hd0 hsym ha hG'
    (isHelmholtzProjection_gradient_constantCoefficientPotential_of_hasGaussianTail hd0 hsym ha hFm)
  rw [hsplit, hu] at h2
  have hgrad : ∀ x, gradient (WhiteNoise.constantCoefficientPotential a F +
      WhiteNoise.constantCoefficientPotential a N) x =
      gradient (WhiteNoise.constantCoefficientPotential a F) x +
        gradient (WhiteNoise.constantCoefficientPotential a N) x := fun x => by
    funext i
    simp only [gradient, coordinateDerivative, Pi.add_apply]
    rw [fderiv_add ((huF.differentiable (by simp)).differentiableAt)
        ((huN.differentiable (by simp)).differentiableAt), add_apply]
  calc ∫ x, euclideanSq (G' x - G x)
      = ∫ x, euclideanSq (gradient (WhiteNoise.constantCoefficientPotential a N) x) := by
        refine integral_congr_ae ?_
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1, hx2, hgrad, add_sub_cancel_left]
    _ ≤ ∫ x, euclideanSq (N x) :=
        integral_euclideanSq_gradient_constantCoefficientPotential_le_of_hasGaussianTail hd0 hsym
          ha hN
    _ = ∫ x, euclideanSq (heatKernel (0 : Vec d) m x • v) := by
        congr 1
        funext x
        simp only [hNdef, euclideanSq, dot, Pi.neg_apply, neg_mul_neg]
    _ ≤ _ := integral_euclideanSq_heatKernel_smul_le hm v

universe u

/-- **Theorem 5.32, (5.137) jointly with (5.77)-(5.78), from Lemma 5.35**
(`theorem_5_32_testFunctions` of `drafts/ch5-516-525-526-532-statements.lean:247`): for
`F_j ∈ C_c^∞(ℝᵈ; ℝᵈ)` and `G_j = P_ā F_j`, the vector of the left sides of (5.77), (5.78) and
(5.137) converges in law to `(W(f ⊗ c(p, q)), W(Φ ⊗ c(p, q)), -W(L_{e_j} G_j))`.

Proof (AKM 15125-15176): with `F_{j,m} = F_j − Φ_{m+1} ∫ F_j` (5.144), which has mean zero and
Gaussian tails, the zero-mean argument
(`theorem_5_32_testFunctions_gaussianTail_of_lemma_5_35`, with the reduction (5.137) ⇐ (5.138)
for `F_{j,m}` from `tendstoInMeasure_correctorFluctuation_sub_smoothed_meanPart`) gives the limit
`Y_m` with `G_{j,m} = P_ā F_{j,m}`. As `m → ∞`, `Y_m → Y` in probability
(`integral_euclideanSq_sub_helmholtz_meanPart_le`, `measure_le_abs_sub_isVectorWhiteNoise_le`),
and (5.145) is `tendsto_limsup_measure_correctorFluctuation_meanPart`; [26, Thm 3.2]
(`tendstoInDistribution_of_approx`) concludes. Filled gap (AKM 15134-15137, 'elementary to
verify'): the arguments for `F_m = F − Φ_m∫F`, verified by linearity: the compactly supported part
by the `C_c^∞` chain, the heat-kernel part by Theorem 4.1-type bounds. -/
theorem theorem_5_32_testFunctions_of_lemma_5_35 (hd : 2 ≤ d)
    (h535 : Lemma535Statement.{u} d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        ∀ (F : Fin k → Vec d → Vec d) (e : Fin k → Vec d)
          (G : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
          (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) ∧ HasCompactSupport (F j)) →
          (∀ j, WhiteNoise.IsHelmholtzProjection S.homogenized (F j) (fun x => (G j x).ofLp)) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim
                (fun i => r ^ ((d : ℝ) / 2) * ∫ x, (f i : Vec d → ℝ) x *
                  (J1Heat a (r • x) (r ^ η) (pf i) (qf i) -
                    ∫ a', J1Heat a' (r • x) (r ^ η) (pf i) (qf i) ∂P))
                (fun l => r ^ ((d : ℝ) / 2) * (J1Heat a (r • z l) r (pz l) (qz l) -
                  ∫ a', J1Heat a' (r • z l) r (pz l) (qz l) ∂P)))
              (fun j => correctorFluctuation S (e j) r (F j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o))
          (fun _ => P) Pw := by
  obtain ⟨η', h1, h2, H⟩ := theorem_5_32_testFunctions_gaussianTail_of_lemma_5_35 hd h535
  refine ⟨η', h1, h2, fun Λ hΛ P hP S => ?_⟩
  have := hP.1
  intro η₁ hη₁ μ hμ hQ Ω _ Pw _ W hW η hη hη1 m n k f hf pf qf z pz qz φ hφ F e G hF hG
  have hd0 : 0 < d := by omega
  have ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ) := fun ξ =>
    (S.homogenizedMatrixBounds (by linarith) ξ).1
  have hη0 : 0 ≤ η := by linarith
  have hpos : ∀ p : ℕ, (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := fun p => by positivity
  have hone : ∀ p : ℕ, (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := fun p => by
    exact_mod_cast Nat.succ_pos p
  have hFT : ∀ j, HasGaussianTail (F j) := fun j =>
    hasGaussianTail_of_hasCompactSupport (hF j).1 (hF j).2
  -- `F_{j,m} = F_j − Φ_{m+1} ∫ F_j`, (5.144)
  set Fm : ℕ → Fin k → Vec d → Vec d :=
    fun p j x => F j x - heatKernel 0 ((p + 1 : ℕ) : ℝ) x • ∫ y, F j y with hFmdef
  have hFmT : ∀ p j, HasGaussianTail (Fm p j) := fun p j =>
    hasGaussianTail_meanPart (hF j).1 (hF j).2 (hpos p)
  have hFmean : ∀ p j i, ∫ y, Fm p j y i = 0 := fun p j i =>
    integral_meanPart_apply_eq_zero ((hF j).1.continuous.integrable_of_hasCompactSupport (hF j).2)
      (hpos p) i
  have hFsub : ∀ p j (T : HomogenizationData P) (e' : Vec d), euclideanNorm e' < 1 →
      TendstoInMeasure P (fun r a => correctorFluctuation T e' r (Fm p j) a -
        smoothedCorrectorFluctuation T e' η r (Fm p j) a) atTop 0 := fun p j T e' he' =>
    tendstoInMeasure_correctorFluctuation_sub_smoothed_meanPart hd hΛ hP T he' (hF j).1 (hF j).2
      (hone p) hη0 hη1
  -- `G_{j,m} = P_ā F_{j,m}`
  have hLm := fun p j =>
    memLp_toLp_gradient_helmholtzPotential hd0 S.symmetric ha (hFmT p j) (hFmean p j)
  set Gm : ℕ → Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) :=
    fun p j => (hLm p j).2.2.toLp _ with hGmdef
  have hGm : ∀ p j, WhiteNoise.IsHelmholtzProjection S.homogenized (Fm p j)
      (fun x => (Gm p j x).ofLp) := fun p j => by
    refine isHelmholtzProjection_congr_ae
      (isHelmholtzProjection_gradient_constantCoefficientPotential_of_hasGaussianTail hd0
        S.symmetric ha (hFmT p j)) ?_
    filter_upwards [(hLm p j).2.2.coeFn_toLp] with x hx
    rw [hx]
  have hX := fun p => H Λ hΛ P hP S η₁ hη₁ μ hμ hQ Ω Pw W hW η hη hη1 m n k f hf pf qf z pz qz φ
    hφ (Fm p) e (Gm p) (hFmT p) (hFmean p) (hFsub p) (hGm p)
  refine tendstoInDistribution_of_approx (Ωm := fun _ => Ω) (ν := fun _ => Pw) hX ?_ ?_ ?_
  · -- `Y_m → Y`
    have hmeasY : ∀ Gs : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
        Measurable (fun o => (Sum.elim
          (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
            (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
          (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (Gs j)) o) :
            (Fin m ⊕ Fin n) ⊕ Fin k → ℝ)) := fun Gs => by
      refine measurable_pi_iff.mpr fun i => ?_
      rcases i with (i | l) | j
      · exact hW.1 _
      · exact hW.1 _
      · exact (hW.1 _).neg
    refine TendstoInMeasure.tendstoInDistribution_of_aemeasurable ?_
      (fun p => (hmeasY (Gm p)).aemeasurable) (hmeasY G).aemeasurable
    have key : TendstoInMeasure Pw (fun (p : ℕ) o => (Sum.elim
          (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
            (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
          (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (Gm p j)) o) :
            (Fin m ⊕ Fin n) ⊕ Fin k → ℝ) - Sum.elim
          (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
            (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
          (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o)) atTop 0 := by
      refine tendstoInMeasure_pi_526 fun i => ?_
      rcases i with (i | l) | j
      · intro ε hε
        refine (tendsto_congr fun r => ?_).2 tendsto_const_nhds
        simp [hε.not_ge]
      · intro ε hε
        refine (tendsto_congr fun r => ?_).2 tendsto_const_nhds
        simp [hε.not_ge]
      · refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
        set Lj := correctorNoiseMap S.homogenized (e j)
        set q : ℝ := ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (quadFormCovariance μ))‖
        set K : ℝ := q * (‖Lj‖ ^ 2 * euclideanSq (∫ y, F j y)) / ε ^ 2
        set c : ℕ → ℝ := fun p => (4 * Real.pi * ((p + 1 : ℕ) : ℝ) ^ 2) ^ (-(d : ℝ) / 2)
        have hc : Tendsto c atTop (𝓝 0) := by
          have h4 : Tendsto (fun p : ℕ => 4 * Real.pi * ((p + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
            refine Tendsto.const_mul_atTop (by positivity) ?_
            exact (tendsto_pow_atTop two_ne_zero).comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have := (tendsto_rpow_neg_atTop (y := (d : ℝ) / 2) (by positivity)).comp h4
          refine this.congr fun p => ?_
          simp only [Function.comp, c, neg_div]
        have hbound : ∀ p : ℕ, Pw {o | ε ≤ |W (Lj.compLp (G j)) o - W (Lj.compLp (Gm p j)) o|} ≤
            ENNReal.ofReal (K * c p) := fun p => by
          refine (measure_le_abs_sub_isVectorWhiteNoise_le hW _ _ hε).trans
            (ENNReal.ofReal_le_ofReal ?_)
          have hq : 0 ≤ q := norm_nonneg _
          have hI : ∫ x, ‖G j x - Gm p j x‖ ^ 2 ≤
              (4 * Real.pi * ((p + 1 : ℕ) : ℝ) ^ 2) ^ (-(d : ℝ) / 2) *
                euclideanSq (∫ y, F j y) := by
            refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_))
              (integral_euclideanSq_sub_helmholtz_meanPart_le hd0 S.symmetric ha (hFT j)
                (hpos p) (hG j) (hGm p j))
            simp only
            rw [euclideanSq_eq_norm_toLp_sq, WithLp.toLp_sub, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
              norm_sub_rev]
          have hII := integral_norm_compLp_sub_sq_le Lj (G j) (Gm p j)
          have hcp : 0 ≤ c p := by positivity
          calc q * (∫ x, ‖Lj.compLp (G j) x - Lj.compLp (Gm p j) x‖ ^ 2) / ε ^ 2
              ≤ q * (‖Lj‖ ^ 2 * (c p * euclideanSq (∫ y, F j y))) / ε ^ 2 := by
                gcongr
                exact hII.trans (mul_le_mul_of_nonneg_left hI (sq_nonneg _))
            _ = K * c p := by
                simp only [K]
                ring
        have hK : Tendsto (fun p => ENNReal.ofReal (K * c p)) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          refine ENNReal.tendsto_ofReal ?_
          simpa using hc.const_mul K
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK
          (fun p => bot_le) fun p => le_trans (measure_mono fun o ho => ?_) (hbound p)
        change ε ≤ ‖(-W (Lj.compLp (Gm p j)) o - -W (Lj.compLp (G j)) o) - 0‖ at ho
        change ε ≤ |W (Lj.compLp (G j)) o - W (Lj.compLp (Gm p j)) o|
        rw [sub_zero, Real.norm_eq_abs] at ho
        rwa [show -W (Lj.compLp (Gm p j)) o - -W (Lj.compLp (G j)) o =
          W (Lj.compLp (G j)) o - W (Lj.compLp (Gm p j)) o by ring] at ho
    rw [tendstoInMeasure_iff_norm] at key ⊢
    intro ε hε
    simpa only [Pi.zero_apply, sub_zero] using key ε hε
  · -- measurability
    intro r
    rw [aemeasurable_pi_iff]
    intro i
    rcases i with i | j
    · exact (measurable_pi_apply (Sum.inl i)).comp_aemeasurable ((hX 0).forall_aemeasurable r)
    · exact (measurable_correctorFluctuation S (e j) r (hF j).1.continuous).aemeasurable
  · -- (5.145)
    intro ε hε
    have hj := fun j => (tendsto_add_atTop_iff_nat 1).2
      (tendsto_limsup_measure_correctorFluctuation_meanPart hd hΛ hP S (e j)
        (hF j).1.continuous (hF j).2 hε)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hj j
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun p => bot_le) fun p => ?_
    refine (limsup_le_limsup (Eventually.of_forall fun r => ?_)).trans
      (limsup_sum_le_ennreal Finset.univ _)
    refine (measure_mono fun a ha => ?_).trans (measure_iUnion_fintype_le P _)
    by_contra hn
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hn
    refine (not_le.2 ha) ((dist_pi_le_iff hε.le).2 fun i => ?_)
    rcases i with (i | l) | j
    · simp [hε.le]
    · simp [hε.le]
    · exact hn j

end QSH
