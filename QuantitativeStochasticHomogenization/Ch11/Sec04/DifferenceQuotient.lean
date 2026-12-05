import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Difference quotients along a coordinate direction

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4.

For `u` integrable on `U` and a step `t` along the coordinate vector `e_k`, the difference quotient
`x ↦ (u (x + t e_k) - u x) / t` is integrable on any `V ⊆ U` with `V + t e_k ⊆ U`. If `u` has a weak
gradient `g` in `U` and `t n → 0`, these difference quotients converge weakly on an open `V ⊆ U`
to `g · e_k`, that is, after pairing against a smooth test function supported in `V`. The proof
moves the translation onto the test function, whose difference quotient converges boundedly to
`-∂_k φ`, and then applies dominated convergence and the definition of the weak derivative.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Euclidean norm of `t e_k` is `|t|`. -/
theorem euclideanNorm_smul_single (k : Fin d) (t : ℝ) :
    euclideanNorm (t • (Pi.single k 1 : Vec d)) = |t| := by
  have h : euclideanSq (t • (Pi.single k 1 : Vec d)) = t ^ 2 := by
    simp [euclideanSq, dot, Pi.single_apply, sq]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

/-- The scalar product of `t e_k` with `q` is `t * q k`. -/
theorem dot_smul_single (k : Fin d) (t : ℝ) (q : Vec d) :
    dot (t • (Pi.single k 1 : Vec d)) q = t * q k := by
  simp [dot, Pi.single_apply]

/-- Translating an integrable function. -/
private theorem integrableOn_comp_add_aux {U V : Set (Vec d)} {u : Vec d → ℝ}
    (hu : IntegrableOn u U) (c : Vec d) (hc : ∀ x ∈ V, x + c ∈ U) :
    IntegrableOn (fun x => u (x + c)) V :=
  ((measurePreserving_add_right volume c).integrableOn_comp_preimage
    (MeasurableEquiv.addRight c).measurableEmbedding).2 hu |>.mono_set fun x hx => hc x hx

/-- Change of variables for an integral against a test function supported in `V`, where `V + c ⊆ U`.
-/
private theorem setIntegral_mul_comp_add_eq' {U V : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : tsupport φ ⊆ V) (c : Vec d) (hc : ∀ x ∈ V, x + c ∈ U) (F : Vec d → ℝ) :
    ∫ x in V, φ x * F (x + c) = ∫ y in U, φ (y - c) * F y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), zero_mul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (x := y - c) (fun h => hy (by
      simpa using hc _ (hφ h))), zero_mul])]
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Vec d))) (fun y => φ (y - c) * F y) c]
  simp only [add_sub_cancel_right]

/-- An integral against a test function supported in `V ⊆ U` is the same over `V` and over `U`. -/
private theorem setIntegral_mul_eq_of_tsupport {U V : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : tsupport φ ⊆ V) (hVsub : V ⊆ U) (F : Vec d → ℝ) :
    ∫ x in V, φ x * F x = ∫ x in U, φ x * F x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), zero_mul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hVsub (hφ h))), zero_mul])]

/-- The difference quotient of an integrable function is integrable. -/
theorem integrableOn_differenceQuotient {U V : Set (Vec d)} (hVsub : V ⊆ U) (k : Fin d) (t : ℝ)
    (hVU : ∀ x ∈ V, x + t • (Pi.single k 1 : Vec d) ∈ U) {u : Vec d → ℝ}
    (hu : IntegrableOn u U) :
    IntegrableOn (fun x => (u (x + t • (Pi.single k 1 : Vec d)) - u x) / t) V :=
  ((integrableOn_comp_add_aux hu _ hVU).sub (hu.mono_set hVsub)).div_const t

/-- The difference quotient of a smooth compactly supported function converges to `-∂_k φ`. -/
private theorem tendsto_slope_sub_single {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (k : Fin d)
    {t : ℕ → ℝ} (ht0 : ∀ n, t n ≠ 0) (ht : Tendsto t atTop (𝓝 0)) (y : Vec d) :
    Tendsto (fun n => (φ (y - t n • (Pi.single k 1 : Vec d)) - φ y) / t n) atTop
      (𝓝 (-coordinateDerivative k φ y)) := by
  set e : Vec d := Pi.single k 1 with he
  have h1 : HasDerivAt (fun s : ℝ => y - s • e) (-e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub y
  have h2 : HasFDerivAt φ (fderiv ℝ φ y) (y - (0 : ℝ) • e) := by
    simpa using (hφ.differentiable one_ne_zero y).hasFDerivAt
  have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1).tendsto_slope_zero
  have h4 : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall ht0⟩
  have h5 := h3.comp h4
  have hcd : coordinateDerivative k φ y = fderiv ℝ φ y e := rfl
  rw [hcd]
  rw [map_neg] at h5
  refine h5.congr fun n => ?_
  simp [div_eq_inv_mul]

/-- **Difference quotients converge weakly to the weak derivative.** -/
theorem tendsto_setIntegral_differenceQuotient_mul {U V : Set (Vec d)} (hU : IsOpen U)
    (hV : IsOpen V) (hVsub : V ⊆ U) (k : Fin d) {t : ℕ → ℝ} (ht0 : ∀ n, t n ≠ 0)
    (ht : Tendsto t atTop (𝓝 0))
    (hVU : ∀ n, ∀ x ∈ V, x + t n • (Pi.single k 1 : Vec d) ∈ U) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : IntegrableOn u U) (hg : HasWeakGradient U u g)
    {φ : Vec d → ℝ} (hφ : IsSpatialTest V φ) :
    Tendsto (fun n => ∫ x in V, (u (x + t n • (Pi.single k 1 : Vec d)) - u x) / t n * φ x)
      atTop (𝓝 (∫ x in V, g x k * φ x)) := by
  set e : Vec d := Pi.single k 1 with he
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  have hφc : Continuous φ := hφ.1.continuous
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφ.2.1
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hφ.2.1 hφ1 one_ne_zero
  have hφU : IsSpatialTest U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVsub⟩
  have hφsh : ∀ c : Vec d, Continuous fun y => φ (y - c) := fun c =>
    hφc.comp (continuous_id.sub continuous_const)
  have hIU : ∀ c : Vec d, Integrable (fun y => φ (y - c) * u y) (volume.restrict U) := fun c =>
    Integrable.bdd_mul hu (hφsh c).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hCφ _)
  have hIV : ∀ c : Vec d, (∀ x ∈ V, x + c ∈ U) →
      Integrable (fun x => φ x * u (x + c)) (volume.restrict V) := fun c hc =>
    Integrable.bdd_mul (integrableOn_comp_add_aux hu c hc) hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hCφ _)
  have hIV0 : Integrable (fun x => φ x * u x) (volume.restrict V) :=
    Integrable.bdd_mul (hu.mono_set hVsub) hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hCφ _)
  have hIU0 : Integrable (fun y => φ y * u y) (volume.restrict U) := by
    simpa using hIU 0
  -- rewrite the `n`-th integral as an integral over `U` against the difference quotient of `φ`
  have hrw : ∀ n, ∫ x in V, (u (x + t n • e) - u x) / t n * φ x =
      ∫ y in U, u y * ((φ (y - t n • e) - φ y) / t n) := by
    intro n
    calc ∫ x in V, (u (x + t n • e) - u x) / t n * φ x
        = ∫ x in V, (φ x * u (x + t n • e) - φ x * u x) / t n :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
      _ = ((∫ x in V, φ x * u (x + t n • e)) - ∫ x in V, φ x * u x) / t n := by
          rw [integral_div, integral_sub (hIV _ (hVU n)) hIV0]
      _ = ((∫ y in U, φ (y - t n • e) * u y) - ∫ y in U, φ y * u y) / t n := by
          rw [setIntegral_mul_comp_add_eq' hφ.2.2 _ (hVU n) u,
            setIntegral_mul_eq_of_tsupport hφ.2.2 hVsub u]
      _ = ∫ y in U, (φ (y - t n • e) * u y - φ y * u y) / t n := by
          rw [integral_div, integral_sub (hIU _) hIU0]
      _ = ∫ y in U, u y * ((φ (y - t n • e) - φ y) / t n) :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; ring)
  simp_rw [hrw]
  have hlim : ∫ y in U, u y * (-coordinateDerivative k φ y) = ∫ x in V, g x k * φ x := by
    obtain ⟨-, -, hw⟩ := hg k
    have h1 := hw φ hφU
    have h2 := setIntegral_mul_eq_of_tsupport hφ.2.2 hVsub (fun x => g x k)
    simp only [mul_neg, integral_neg, h1, neg_neg]
    rw [setIntegral_congr_fun hV.measurableSet fun x _ => mul_comm (g x k) (φ x), h2]
    exact setIntegral_congr_fun hU.measurableSet fun x _ => mul_comm _ _
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun y => |u y| * L) (fun n => ?_)
    (hu.abs.mul_const _) (fun n => ?_) ?_
  · exact hu.1.mul ((((hφsh _).sub hφc).div_const _).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun y => ?_
    have hd : dist (φ (y - t n • e)) (φ y) ≤ L * |t n| := by
      refine (hL.dist_le_mul _ _).trans_eq ?_
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, Pi.norm_single]
      simp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
    rw [Real.dist_eq] at hd
    have htpos : 0 < |t n| := abs_pos.2 (ht0 n)
    calc |u y| * (|φ (y - t n • e) - φ y| / |t n|) ≤ |u y| * (L * |t n| / |t n|) := by
          gcongr
      _ = |u y| * L := by rw [mul_div_assoc, div_self htpos.ne', mul_one]
  · refine Filter.Eventually.of_forall fun y => ?_
    exact (tendsto_slope_sub_single hφ1 k ht0 ht y).const_mul (u y)

end QSH

end
