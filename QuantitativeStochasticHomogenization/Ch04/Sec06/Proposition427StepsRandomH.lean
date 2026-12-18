import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Change

/-!
# Proposition 4.27, Steps 1-4 in the metric of `ā`, random part I: the formula (4.150^ā)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, (4.150) (p. 182), in the metric of `ā` (gap erratum
E-4.27-S6, item 2; kernels of E-4.156):
`(φ_e ∗ Φ^ā_r)(0) − (φ_e ∗ Φ^ā_R)(0) = ∫ ā∇H^ā · ∇φ_e`, `H^ā = ∫_{r²}^{R²} Φ^ā(t, ·) dt`.

Departure from the printed proof (erratum E-4.27-S6), item 2: the printed (4.150) is the heat equation
`∂_tΦ = ΔΦ` integrated in time and one integration by parts ("As in the proof of the suboptimal
bound (4.148)"); here `∂_tΦ^ā = ∇·ā∇Φ^ā`. It is proved as the identity of Step 0
(`p427_integral_covGaussian_sub_eq`), along the time path `t_k(u) = λ_k(r² + (R² − r²)u)` in an
orthonormal frame `U ā v = λ ⊙ U v`, `u ∈ [0, 1]`:

* the fundamental theorem of calculus in time and one integration by parts per frame direction
  (`integral_rotKernel_sub_eq_integral`, `p427_integral_rotKernel_two_eq`;
  `p427_integral_heatPath_sub_eq_iterated`), and Fubini (`p427_integral_heatGrad_swap`);
* the identification of the frame field with `−ā∇H^ā`: `∂^{(m)}G_u = −(U∇Φ^ā(t))_m`
  (`p427_rotKernel_single_eq`), the change of variables `t = r² + (R² − r²)u`, and
  `∇H^ā = ∫_{r²}^{R²} ∇Φ^ā(t, ·) dt` (`p427_iteratedFDeriv_heatPotential`)
  (`p427_heatField_eq`);
* the identity (`p427_integral_adaptedHeat_sub_eq`) and its almost sure form for a corrector
  (`p427_ae_formula_4_150`, through the heat calculus `Corrector.ae_heatCalculusData`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The time path in the frame of `ā` -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the initial times `λ_k r²` of the time path. -/
def p427HeatAlpha (lam : Fin d → ℝ) (r : ℝ) : Fin d → ℝ := fun k => lam k * r ^ 2

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the rates `λ_k (R² − r²)` of the time path. -/
def p427HeatBeta (lam : Fin d → ℝ) (r R : ℝ) : Fin d → ℝ := fun k => lam k * (R ^ 2 - r ^ 2)

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the times `t_k(u) = λ_k(r² + (R² − r²)u)` of
`Φ^ā(r² + (R² − r²)u, ·)` along the frame of `ā`. -/
def p427HeatTimes (lam : Fin d → ℝ) (r R u : ℝ) : Fin d → ℝ :=
  fun k => p427HeatAlpha lam r k + p427HeatBeta lam r R k * u

theorem p427HeatTimes_eq (lam : Fin d → ℝ) (r R u : ℝ) :
    p427HeatTimes lam r R u = fun k => lam k * (r ^ 2 + (R ^ 2 - r ^ 2) * u) := by
  funext k
  simp only [p427HeatTimes, p427HeatAlpha, p427HeatBeta]
  ring

theorem p427HeatTimes_mem {lam : Fin d → ℝ} {Λ : ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin d) :
    r ^ 2 ≤ p427HeatTimes lam r R u k ∧ p427HeatTimes lam r R u k ≤ Λ * R ^ 2 := by
  simp only [p427HeatTimes_eq]
  have h1 := hlam k
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr hrR 2
  have ht1 : r ^ 2 ≤ r ^ 2 + (R ^ 2 - r ^ 2) * u := by nlinarith [hu.1]
  have ht2 : r ^ 2 + (R ^ 2 - r ^ 2) * u ≤ R ^ 2 := by nlinarith [hu.2]
  have h0 : 0 ≤ r ^ 2 := sq_nonneg r
  constructor <;> nlinarith

/-! ## The fundamental theorem of calculus in time and Fubini -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: **the fundamental theorem of calculus in time and
one integration by parts per frame direction** (the device of Step 0): for `φ` with weak gradient
`g`, both Gaussian integrable,
`∫ G_1 φ − ∫ G_0 φ = ∫₀¹ ∑_m β_m ∫ ∂^{(m)}G_u (q_m · g) du`, `G_u = rotKernel U (t(u)) 0 0`. -/
theorem p427_integral_heatPath_sub_eq_iterated {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {φ : Vec d → ℝ} {g : Vec d → Vec d}
    (hgrad : HasWeakGradient Set.univ φ g) (hφ : GaussianIntegrable φ)
    (hg : ∀ k, GaussianIntegrable (fun y => g y k)) :
    (∫ y, rotKernel U (p427HeatTimes lam r R 1) 0 0 y * φ y) -
        ∫ y, rotKernel U (p427HeatTimes lam r R 0) 0 0 y * φ y =
      ∫ u in Ioc (0 : ℝ) 1, ∑ m, p427HeatBeta lam r R m *
        ∫ y, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * ∑ j, U m j * g y j := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hτ : r ^ 2 ≤ Λ * R ^ 2 :=
    (pow_le_pow_left₀ hr.le hrR 2).trans (le_mul_of_one_le_left (sq_nonneg R) hΛ)
  have hτ0 : (0 : ℝ) < 2 * (Λ * R ^ 2) := by linarith
  have h := integral_rotKernel_sub_eq_integral (α := p427HeatAlpha lam r)
    (β := p427HeatBeta lam r R) hU zero_le_one hr2 hτ
    (fun u hu k => p427HeatTimes_mem hlam hr.le hrR hu k) hφ 0
  refine h.trans (setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_)
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
  have hb := p427HeatTimes_mem hlam hr.le hrR hu'
  have hint : ∀ m, Integrable (fun y => p427HeatBeta lam r R m *
      (rotKernel U (p427HeatTimes lam r R u) (Pi.single m 2) 0 y * φ y)) := by
    intro m
    obtain ⟨B, hB⟩ := exists_abs_rotKernel_le hU hr2 hτ hb (Pi.single m 2) 0
    refine ((hφ.integrable_mul (measurable_rotKernel U _ _ 0).aestronglyMeasurable hτ0
      hB).const_mul (p427HeatBeta lam r R m)).congr
      (Eventually.of_forall fun y => by ring)
  calc ∫ y, (∑ m, p427HeatBeta lam r R m * rotKernel U
          (fun k => p427HeatAlpha lam r k + p427HeatBeta lam r R k * u) (Pi.single m 2) 0 y) * φ y
      = ∫ y, ∑ m, p427HeatBeta lam r R m *
          (rotKernel U (p427HeatTimes lam r R u) (Pi.single m 2) 0 y * φ y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by unfold p427HeatTimes; ring
    _ = ∑ m, p427HeatBeta lam r R m *
          ∫ y, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 2) 0 y * φ y := by
        rw [integral_finsetSum _ fun m _ => hint m]
        exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    _ = _ := Finset.sum_congr rfl fun m _ => by
        rw [p427_integral_rotKernel_two_eq hU hgrad hφ hg hr2 hτ hb 0 m]

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: **Fubini** for one frame direction of the time
path: for `h` Gaussian integrable,
`∫ (∫₀¹ ∂^{(m)}G_u(y) du) h(y) dy = ∫₀¹ ∫ ∂^{(m)}G_u(y) h(y) dy du`, both sides integrable. -/
theorem p427_integral_heatGrad_swap {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (m : Fin d) {h : Vec d → ℝ} (hh : GaussianIntegrable h) :
    Integrable (fun y => (∫ u in Ioc (0 : ℝ) 1,
        rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y) * h y) ∧
      Integrable (fun u => ∫ y, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * h y)
        (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      ∫ y, (∫ u in Ioc (0 : ℝ) 1, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y) *
          h y =
        ∫ u in Ioc (0 : ℝ) 1,
          ∫ y, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * h y := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hτ : r ^ 2 ≤ Λ * R ^ 2 :=
    (pow_le_pow_left₀ hr.le hrR 2).trans (le_mul_of_one_le_left (sq_nonneg R) hΛ)
  obtain ⟨B, -, hB0⟩ := exists_abs_anisoKernel_le (Pi.single m 1 : Fin d → ℕ) hr2 hτ
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, |rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y|
      ≤ B * euclideanHeatKernel (2 * (Λ * R ^ 2)) (0 - y) := fun u hu y => by
    have h := hB0 _ (p427HeatTimes_mem hlam hr.le hrR hu) (U *ᵥ (0 - y))
    rwa [euclideanHeatKernel_mulVec_of_orthogonal hU] at h
  set s : ℝ := 2 * (Λ * R ^ 2) with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hw : Measurable fun p : Vec d × ℝ => U *ᵥ (0 - p.1) :=
    ((continuous_mulVec U).comp (continuous_const.sub continuous_fst)).measurable
  have ht : Measurable fun p : Vec d × ℝ => p427HeatTimes lam r R p.2 := by
    show Measurable fun p : Vec d × ℝ =>
      fun k => p427HeatAlpha lam r k + p427HeatBeta lam r R k * p.2
    fun_prop
  have hKm : Measurable fun p : Vec d × ℝ =>
      rotKernel U (p427HeatTimes lam r R p.2) (Pi.single m 1) 0 p.1 :=
    (measurable_anisoKernel_uncurry _).comp (ht.prodMk hw)
  have hF : Integrable (fun p : Vec d × ℝ =>
      rotKernel U (p427HeatTimes lam r R p.2) (Pi.single m 1) 0 p.1 * h p.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hG : Integrable
        (fun p : Vec d × ℝ => (B * (euclideanHeatKernel s (0 - p.1) * |h p.1|)) * 1)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      ((hh.2 s hs0 0).const_mul B).mul_prod (integrable_const (1 : ℝ))
    refine hG.mono' (hKm.aestronglyMeasurable.mul hh.1.comp_fst) ?_
    have hae := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    calc |rotKernel U (p427HeatTimes lam r R p.2) (Pi.single m 1) 0 p.1| * |h p.1|
        ≤ (B * euclideanHeatKernel s (0 - p.1)) * |h p.1| :=
          mul_le_mul_of_nonneg_right (hB p.2 (Ioc_subset_Icc_self hp) p.1) (abs_nonneg _)
      _ = _ := by ring
  have hL : (fun y => (∫ u in Ioc (0 : ℝ) 1,
      rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y) * h y) =
      fun y => ∫ u in Ioc (0 : ℝ) 1,
        rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y * h y :=
    funext fun y => (integral_mul_const _ _).symm
  refine ⟨?_, hF.integral_prod_right, ?_⟩
  · rw [hL]
    exact hF.integral_prod_left
  · rw [hL]
    exact integral_integral_swap hF

/-! ## The frame field is `−ā∇H^ā` -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the Gaussian of the frame at time `t` is
`Φ^ā(t, ·)`, `Q = Uᵀ diag(√λ)` (`p427AdaptedHeatKernel_frameRoot`; `Φ^ā(t, ·)` is even). -/
theorem p427_rotKernel_frame_eq {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ k, 0 < lam k) {t : ℝ} (ht : 0 < t) :
    rotKernel U (fun k => lam k * t) 0 0 = p427AdaptedHeatKernel (p427FrameRoot U lam) t := by
  funext y
  rw [← p427AdaptedHeatKernel_frameRoot hU hlam ht 0 y]
  unfold p427AdaptedHeatKernel
  rw [zero_sub, Matrix.mulVec_neg, euclideanHeatKernel_neg]

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the frame kernel is a derivative of `Φ^ā(t)`,
`∂^{(m)}G(y) = −Σ_i U_{mi} ∂_iΦ^ā(t, y)` (`fderiv_rotKernel_apply` in the direction `q_m`). -/
theorem p427_rotKernel_single_eq {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ k, 0 < lam k) {t : ℝ} (ht : 0 < t) (m : Fin d) (y : Vec d) :
    rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 y =
      -∑ i, U m i * coordinateDerivative i (p427AdaptedHeatKernel (p427FrameRoot U lam) t) y := by
  have hpos : ∀ k, 0 < lam k * t := fun k => mul_pos (hlam k) ht
  have h := fderiv_rotKernel_apply U hpos (n := 0) (fun _ => zero_le_one) 0 y
    (U.transpose *ᵥ Pi.single m 1)
  rw [mulVec_transpose_mulVec_single hU, sum_single_mul, zero_add,
    p427_rotKernel_frame_eq hU hlam ht, fderiv_apply_eq_sum_coordinateDerivative] at h
  simp only [p427_transpose_mulVec_single_apply] at h
  linarith

/-- `∂_i[c f(Q ·)](y) = c Σ_k Q_{ki} ∂_kf(Qy)`. -/
private theorem p427_coordinateDerivative_adapted_r369 (Q : Mat d) {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (fun z => c * f (Q *ᵥ z)) y =
      c * ∑ k, Q k i * coordinateDerivative k f (Q *ᵥ y) := by
  have h := congrFun (p427_gradient_const_mul (g := fun z => f (Q *ᵥ z)) c
    ((hf.comp (p427MulVecCLM Q).differentiable) y)) i
  rw [p427_gradient_comp_mulVec Q hf] at h
  refine h.trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rfl

/-- (fill) `∂_kH(x) = ∫_{r²}^{R²} ∂_kΦ(t, x) dt`, the integrand being integrable
(`p427_iteratedFDeriv_heatPotential` at `n = 1`). -/
private theorem p427_coordinateDerivative_heatPotential_r369 {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (k : Fin d) (x : Vec d) :
    IntegrableOn (fun t => coordinateDerivative k (euclideanHeatKernel t) x)
        (Ioc (r ^ 2) (R ^ 2)) ∧
      coordinateDerivative k (p427HeatPotential r R) x =
        ∫ t in Ioc (r ^ 2) (R ^ 2), coordinateDerivative k (euclideanHeatKernel t) x := by
  have hI := p427_integrableOn_iteratedFDeriv_heat (d := d) hr R 1 x
  have he : ∀ f : Vec d → ℝ,
      coordinateDerivative k f x = iteratedFDeriv ℝ 1 f x (fun _ => unitVector k) := fun f => by
    rw [iteratedFDeriv_one_apply]
    rfl
  refine ⟨?_, ?_⟩
  · have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vec d) ℝ
      (fun _ => unitVector k)).integrable_comp hI
    exact h.congr (Eventually.of_forall fun t => (he _).symm)
  · rw [he, p427_iteratedFDeriv_heatPotential hr hrR 1, ContinuousMultilinearMap.integral_apply hI]
    exact integral_congr_ae (Eventually.of_forall fun t => (he _).symm)

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: **the frame field is `−ā∇H^ā`**. For a frame
`U ā v = λ ⊙ U v` (`λ > 0`) and `Q = Uᵀ diag(√λ)`,
`Σ_m β_m U_{mj} ∫₀¹ ∂^{(m)}G_u(y) du = −(ā∇H^ā(y))_j`, by `∂^{(m)}G_u = −(U∇Φ^ā(t(u)))_m`,
the change of variables `t = r² + (R² − r²)u` and `∇H^ā = ∫_{r²}^{R²} ∇Φ^ā(t, ·) dt`. -/
theorem p427_heatField_eq {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ k, 0 < lam k) {A : Mat d}
    (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (y : Vec d) (j : Fin d) :
    ∑ m, p427HeatBeta lam r R m * U m j *
        ∫ u in Ioc (0 : ℝ) 1, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y =
      -(A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y) j := by
  set Q := p427FrameRoot U lam with hQ
  set D := |Q.det|⁻¹ with hD
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hC4 := fun k => p427_coordinateDerivative_heatPotential_r369 (d := d) hr hrR k (Q⁻¹ *ᵥ y)
  set F : Fin d → ℝ → ℝ := fun m t => rotKernel U (fun k => lam k * t) (Pi.single m 1) 0 y
    with hF
  -- the time integral of the frame kernel
  have hFt : ∀ m, ∫ t in Ioc (r ^ 2) (R ^ 2), F m t =
      -∑ i, U m i * coordinateDerivative i (p427AdaptedHeatPotential Q r R) y := by
    intro m
    have hpt : ∀ t ∈ Ioc (r ^ 2) (R ^ 2), F m t = -∑ i, U m i * (D * ∑ k, Q⁻¹ k i *
        coordinateDerivative k (euclideanHeatKernel t) (Q⁻¹ *ᵥ y)) := by
      intro t ht
      simp only [hF]
      rw [p427_rotKernel_single_eq hU hlam (hr2.trans ht.1) m y]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show p427AdaptedHeatKernel Q t = fun z => D * euclideanHeatKernel t (Q⁻¹ *ᵥ z) from rfl,
        p427_coordinateDerivative_adapted_r369 Q⁻¹
          ((p427_contDiff_heat t).differentiable (by simp)) D i y]
    have hint : ∀ k, IntegrableOn
        (fun t => coordinateDerivative k (euclideanHeatKernel (d := d) t) (Q⁻¹ *ᵥ y))
        (Ioc (r ^ 2) (R ^ 2)) := fun k => (hC4 k).1
    have hint2 : ∀ i, IntegrableOn (fun t => ∑ k, Q⁻¹ k i *
        coordinateDerivative k (euclideanHeatKernel (d := d) t) (Q⁻¹ *ᵥ y))
        (Ioc (r ^ 2) (R ^ 2)) := fun i =>
      integrable_finsetSum _ fun k _ => (hint k).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_neg,
      integral_finsetSum _ fun i _ => ((hint2 i).const_mul D).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (hint k).const_mul _,
      show p427AdaptedHeatPotential Q r R = fun z => D * p427HeatPotential r R (Q⁻¹ *ᵥ z) from
        funext fun z => p427AdaptedHeatPotential_eq Q r R z,
      p427_coordinateDerivative_adapted_r369 Q⁻¹
        ((p427_contDiff_heatPotential hr hrR).differentiable (by simp)) D i y]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (hC4 k).2]
  -- the change of variables `t = r² + (R² − r²)u`
  have hFu : ∀ m, (R ^ 2 - r ^ 2) * ∫ u in Ioc (0 : ℝ) 1,
      rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y =
        ∫ t in Ioc (r ^ 2) (R ^ 2), F m t := by
    intro m
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (F m)
      (R ^ 2 - r ^ 2) (r ^ 2)
    rw [mul_zero, zero_add, mul_one, sub_add_cancel, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hle, smul_eq_mul] at h
    rw [← h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    simp only [hF, p427HeatTimes_eq]
    congr 1
    funext k
    ring
  -- `ā = Uᵀ diag(λ) U`
  have hAv : ∀ v : Vec d, (A *ᵥ v) j = ∑ m, U m j * (lam m * (U *ᵥ v) m) := by
    intro v
    have h1 : A *ᵥ v = U.transpose *ᵥ (U *ᵥ (A *ᵥ v)) := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [h1, hA v]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hAv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  calc p427HeatBeta lam r R m * U m j *
        ∫ u in Ioc (0 : ℝ) 1, rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y
      = lam m * U m j * ((R ^ 2 - r ^ 2) * ∫ u in Ioc (0 : ℝ) 1,
          rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y) := by
        simp only [p427HeatBeta]
        ring
    _ = lam m * U m j *
          -∑ i, U m i * coordinateDerivative i (p427AdaptedHeatPotential Q r R) y := by
        rw [hFu m, hFt m]
    _ = _ := by
        simp only [Matrix.mulVec, dotProduct, gradient]
        ring

/-! ## The formula (4.150^ā) -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: **(4.150^ā), deterministic form**. For a frame
`U ā v = λ ⊙ U v` with `1 ≤ λ_k ≤ Λ`, `Q = Uᵀ diag(√λ)` (`QQᵀ = ā`), `0 < r ≤ R` and `φ` with
weak gradient `g`, both Gaussian integrable,
`∫ Φ^ā(r², 0 − y) φ(y) dy − ∫ Φ^ā(R², 0 − y) φ(y) dy = ∫ ā∇H^ā · g`. -/
theorem p427_integral_adaptedHeat_sub_eq {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {A : Mat d}
    (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hgrad : HasWeakGradient Set.univ φ g)
    (hφ : GaussianIntegrable φ) (hg : ∀ k, GaussianIntegrable (fun y => g y k)) :
    (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) * φ y) -
        ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (R ^ 2) (0 - y) * φ y =
      ∫ y, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y) (g y) := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have h1 : (fun y => p427AdaptedHeatKernel (p427FrameRoot U lam) (R ^ 2) (0 - y) * φ y) =
      fun y => rotKernel U (p427HeatTimes lam r R 1) 0 0 y * φ y := funext fun y => by
    rw [p427AdaptedHeatKernel_frameRoot hU hlam0 (pow_pos (hr.trans_le hrR) 2),
      p427HeatTimes_eq]
    congr 3
    funext k
    ring
  have h0 : (fun y => p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) * φ y) =
      fun y => rotKernel U (p427HeatTimes lam r R 0) 0 0 y * φ y := funext fun y => by
    rw [p427AdaptedHeatKernel_frameRoot hU hlam0 (pow_pos hr 2), p427HeatTimes_eq]
    congr 3
    funext k
    ring
  have hh : ∀ m : Fin d, GaussianIntegrable (fun y => ∑ j, U m j * g y j) := fun m =>
    GaussianIntegrable.sum _ fun j _ => (hg j).const_mul _
  have hsw := fun m => p427_integral_heatGrad_swap hU hΛ hlam hr hrR m (hh m)
  have hdot : ∀ y, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y)
      (g y) = -∑ m, p427HeatBeta lam r R m * ((∫ u in Ioc (0 : ℝ) 1,
        rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y) * ∑ j, U m j * g y j) := by
    intro y
    have hi : ∀ i, (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y) i =
        -∑ m, p427HeatBeta lam r R m * U m i * ∫ u in Ioc (0 : ℝ) 1,
          rotKernel U (p427HeatTimes lam r R u) (Pi.single m 1) 0 y := fun i => by
      rw [p427_heatField_eq hU hlam0 hA hr hrR y i, neg_neg]
    simp only [dot, hi, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← neg_sub, h1, h0, p427_integral_heatPath_sub_eq_iterated hU hΛ hlam hr hrR hgrad hφ hg,
    integral_congr_ae (Eventually.of_forall hdot), integral_neg,
    integral_finsetSum _ fun m _ => ((hsw m).1.const_mul _),
    integral_finsetSum _ fun m _ => ((hsw m).2.1.const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_const_mul, (hsw m).2.2]

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: **(4.150^ā)** (p. 182 in the metric of
`ā`). For a first-order corrector `φ_e` and a frame `U ā v = λ ⊙ U v` of a matrix `ā` with
`1 ≤ λ_k ≤ Λ` (`Q = Uᵀ diag(√λ)`, `QQᵀ = ā`), almost surely, for all `0 < r ≤ R`,
`(φ_e ∗ Φ^ā_r)(0) − (φ_e ∗ Φ^ā_R)(0) = ∫ ā∇H^ā · ∇φ_e` (heat calculus
`Corrector.ae_heatCalculusData`). -/
theorem p427_ae_formula_4_150 {Λ : ℝ} (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {A : Mat d}
    (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) :
    ∀ᵐ a ∂P, ∀ r R : ℝ, 0 < r → r ≤ R →
      (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) * φ.potential a y) -
          ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (R ^ 2) (0 - y) * φ.potential a y =
        ∫ y, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y)
          (φ.grad a y) := by
  filter_upwards [Corrector.ae_heatCalculusData hΛ φ] with a hH r R hr hrR
  exact p427_integral_adaptedHeat_sub_eq hU hΛ hlam hA hr hrR hH.weak_gradient
    ⟨hH.aestronglyMeasurable, fun t ht x => hH.integrable_abs ht x⟩
    (fun k => ⟨hH.aestronglyMeasurable_grad k, fun t ht x => hH.integrable_grad t ht x k⟩)

end QSH
