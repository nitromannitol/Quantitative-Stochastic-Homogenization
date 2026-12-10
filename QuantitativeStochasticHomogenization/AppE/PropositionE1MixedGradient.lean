import QuantitativeStochasticHomogenization.AppE.PropositionE1Mixed

/-!
# Proposition E.1 from Lemma E.8: `D2` is the mixed weak derivative

Sixth piece of the proof of Proposition E.1 from Lemma E.8: the first clause of (E.9) in
`propositionE1_statement`, for almost every `(x, t)` with `t > 0` and every `i`,
`∇_y (∇ₓP(t, x, ·))_i = D2(t, x, ·)_i` weakly in `ℝ^d`, where
`D2(t, x, y) = ∫ ∇ₓP(t/2, x, ξ) ⊗ ∇_yP(t/2, ξ, y) dξ`.

* The semigroup identity for `∇_yP` (`SemigroupRegularity.gradY_ae_eq_superposition` with the
  Dirac mass at `t/2`) and the symmetry of `P` give, for every `y` and almost every `x`,
  `∇ₓP(t, x, y) = ∫ ∇ₓP(t/2, x, ξ) P(t/2, ξ, y) dξ`; Fubini turns this into: for almost
  every `x`, for almost every `y`.
* For almost every `x`, `ξ ↦ ∇ₓP(t/2, x, ξ)` is integrable (`ae_lintegral_pole_lt_top`: the
  weighted bound `lintegral_ball_pole_le` on the balls of a countable cover, and
  Cauchy–Schwarz), and `∫ |∇_yP(t/2, ξ, y)| dy` is bounded uniformly in `ξ`
  (`SemigroupRegularity.lintegral_gradY_le`); the weak gradient of the superposition is then
  `D2(t, x, ·)_i` (`SemigroupRegularity.hasWeakGradient_superposition`).
* The good set of `(x, t)` is measurable, which turns "for every `t`, for almost every `x`" into
  "for almost every `(x, t)`".

Main result: `ae_hasWeakGradient_D2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {u : Vec d → Vec d × ℝ → ℝ}
  {Du : Vec d → Vec d × ℝ → Vec d}

/-! ## Tools -/

/-- Weak gradients on `ℝ^d` only see the function up to null sets. -/
theorem hasWeakGradient_congr_ae {f g : Vec d → ℝ} {Dg : Vec d → Vec d} (hfg : f =ᵐ[volume] g)
    (h : HasWeakGradient univ g Dg) : HasWeakGradient univ f Dg := by
  intro i
  obtain ⟨h1, h2, h3⟩ := h i
  refine ⟨LocallyIntegrableOn.congr (by rw [Measure.restrict_univ]; exact hfg.symm) h1, h2,
    fun φ hφ => ?_⟩
  rw [← h3 φ hφ]
  refine integral_congr_ae ?_
  rw [Measure.restrict_univ]
  filter_upwards [hfg] with y hy
  rw [hy]

/-- A Euclidean ball is open. -/
theorem isOpen_ball_g (z : Vec d) (r : ℝ) : IsOpen (ball z r) := by
  show IsOpen {y : Vec d | euclideanNorm (y - z) < r}
  exact isOpen_lt (continuous_euclideanNorm'.comp (continuous_id.sub continuous_const))
    continuous_const

/-- **Almost everywhere from almost everywhere on every ball of a fixed radius** (a countable
dense set of centres covers `ℝ^d`). -/
theorem ae_of_ae_restrict_ball {p : Vec d → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ q, ∀ᵐ w ∂(volume.restrict (ball q r)), p w) : ∀ᵐ w, p w := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  have hcov : ∀ w, ∃ q ∈ D, w ∈ ball q r := by
    intro w
    obtain ⟨q, hqD, hqb⟩ := hDd.exists_mem_open (isOpen_ball_g w r) ⟨w, mem_ball_self' w hr⟩
    refine ⟨q, hqD, ?_⟩
    show euclideanNorm (w - q) < r
    rw [euclideanNorm_sub_comm_g]
    exact hqb
  have hnull : ∀ q, volume ({w | ¬ p w} ∩ ball q r) = 0 := fun q => by
    have h2 := (ae_restrict_iff' (measurableSet_ball' q r)).1 (h q)
    rw [ae_iff] at h2
    exact measure_mono_null (fun w hw => fun hw' => hw.1 (hw' hw.2)) h2
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) ((measure_biUnion_null_iff hDc).2 fun q _ => hnull q)
  obtain ⟨q, hqD, hq⟩ := hcov w
  exact mem_biUnion hqD ⟨hw, hq⟩

private theorem euclideanSq_sub_comm_w (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem abs_le_euclideanNorm_w (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (norm_le_euclideanNorm x)

/-- `∫ e^{-c|q - ξ|²/s} dξ < ∞` for `c, s > 0`. -/
theorem lintegral_exp_neg_lt_top {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (q : Vec d) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (-c * euclideanSq (q - ξ) / s)) < ⊤ := by
  have e : ∀ ξ, -c * euclideanSq (q - ξ) / s = -(4 * c) * euclideanSq (ξ - q) / (4 * s) :=
    fun ξ => by rw [euclideanSq_sub_comm_w]; ring
  simp_rw [e]
  rw [SemigroupRegularity.lintegral_exp_neg_euclideanSq_sub (by positivity) hs q]
  exact ENNReal.ofReal_lt_top

/-! ## `∇ₓP(s/2, x, ·)` is integrable for almost every `x` -/

/-- **`L¹` of `∇ₓP(s/2, x, ·)` in the pole, for almost every `x`**: on each ball `B_r(q)`,
`r = √(s/2)`, the weighted bound `lintegral_ball_pole_le` with `θ = e^{α₀|q - ξ|²/(2s)}` is finite,
and Cauchy–Schwarz against `θ⁻¹` gives the `L¹` bound. -/
theorem ae_lintegral_pole_lt_top (hE : ∀ y, E8Column β C a y (u y) (Du y)) (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ w : Vec d, ∫⁻ ξ, ENNReal.ofReal (euclideanNorm (gradY u (s / 2) ξ w)) < ⊤ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_of_coefficientField' hd a)
  have hα := half_inv_mem hΛ
  set α := (2 * Λ)⁻¹ with hαdef
  have hα₀ : 0 < α / 2 := by linarith [hα.1]
  have h01 : α / 2 < α := by linarith [hα.1]
  set α₀ := α / 2 with hα₀def
  set r := Real.sqrt (s / 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  refine ae_of_ae_restrict_ball hr0 fun q => ?_
  have hθm : Measurable (fun ξ : Vec d => Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s))) :=
    (Real.continuous_exp.comp (by unfold euclideanSq dot; fun_prop)).measurable
  have hB := lintegral_ball_pole_le hE hs hα₀ h01 hα q hr0 le_rfl hθm
  have hRHS : ∫⁻ ξ, ENNReal.ofReal (Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s)) *
      Real.exp (-α₀ * euclideanSq (q - ξ) / s)) < ⊤ := by
    have e : ∀ ξ, Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s)) *
        Real.exp (-α₀ * euclideanSq (q - ξ) / s) =
          Real.exp (-α₀ * euclideanSq (q - ξ) / (2 * s)) := fun ξ => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [e]
    exact lintegral_exp_neg_lt_top hα₀ (by positivity) q
  have hfin : ∫⁻ w in ball q r, ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
      ENNReal.ofReal (Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s))) ≠ ⊤ :=
    (lt_of_le_of_lt hB (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (volume_ball_ne_top_g 0 r).lt_top) ENNReal.ofReal_lt_top)
      hRHS)).ne
  have hae := ae_lt_top (measurable_lintegral_pole hE s hθm) hfin
  have hinv : ∫⁻ ξ, ENNReal.ofReal ((Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s)))⁻¹) < ⊤ := by
    have e : ∀ ξ, (Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s)))⁻¹ =
        Real.exp (-α₀ * euclideanSq (q - ξ) / (2 * s)) := fun ξ => by
      rw [← Real.exp_neg]; congr 1; ring
    simp_rw [e]
    exact lintegral_exp_neg_lt_top hα₀ (by positivity) q
  filter_upwards [hae] with w hw
  set θ : Vec d → ℝ := fun ξ => Real.exp (α₀ * euclideanSq (q - ξ) / (2 * s)) with hθ
  have hmA : Measurable (fun ξ => ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
      ENNReal.ofReal (θ ξ)) :=
    (measurable_gradY_sq_pole hE (s / 2) w).mul (ENNReal.measurable_ofReal.comp hθm)
  have hmB : Measurable (fun ξ => ENNReal.ofReal ((θ ξ)⁻¹)) :=
    ENNReal.measurable_ofReal.comp hθm.inv
  have e : ∀ ξ, ENNReal.ofReal (euclideanNorm (gradY u (s / 2) ξ w)) =
      (ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) * ENNReal.ofReal (θ ξ)) ^ (1 / (2 : ℝ)) *
        (ENNReal.ofReal ((θ ξ)⁻¹)) ^ (1 / (2 : ℝ)) := by
    intro ξ
    have h0 : 0 < θ ξ := Real.exp_pos _
    have hq : 0 ≤ euclideanSq (gradY u (s / 2) ξ w) := by
      unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [← ENNReal.ofReal_mul hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity), mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
    rfl
  rw [lintegral_congr e]
  refine lt_of_le_of_lt (ENNReal.lintegral_mul_norm_pow_le hmA.aemeasurable hmB.aemeasurable
    (by norm_num) (by norm_num) (by norm_num)) ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hinv.ne)

/-! ## The mixed weak derivative -/

/-- `ζ ↦ ∫ ∇ₓP(t/2, x, ξ)_i P(t/2, ξ, y) dξ`, the superposition representing `∇ₓP(t, x, y)_i`. -/
def superposedGradX (u : Vec d → Vec d × ℝ → ℝ) (i : Fin d) (z : Vec d × ℝ) (y : Vec d) : ℝ :=
  ∫ ξ, gradX u (z.2 / 2) z.1 ξ i * green u (z.2 / 2) ξ y

/-- The data of Lemma E.8 give the hypotheses of the `SemigroupRegularity` lemmas, with one
constant and one exponent. -/
theorem semigroup_hyps (hE : ∀ y, E8Column β C a y (u y) (Du y)) (hd : 0 < d) :
    ∃ C₀ α₀ : ℝ, 0 ≤ C₀ ∧ 0 < α₀ ∧ SemigroupRegularity.HasGaussianBound (green u) C₀ α₀ ∧
      SemigroupRegularity.HasGradYCylinderBound (gradY u) C₀ α₀ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_of_coefficientField' hd a)
  have hα := half_inv_mem hΛ
  set α := (2 * Λ)⁻¹ with hαdef
  have hα₀ : 0 < α / 2 := by linarith [hα.1]
  have h01 : α / 2 < α := by linarith [hα.1]
  have hα₀Λ : α / 2 ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨hα₀, h01.trans hα.2⟩
  set C₁ : ℝ := 2 * Real.sqrt ((3 / 2) ^ d) * (C α * (3 / 4) ^ (-(d : ℝ) / 2)) *
    Real.exp (9 * (α * (α / 2) / (α - α / 2)) / 16) with hC₁
  have hCα := (hE 0).C_nonneg hα₀Λ
  refine ⟨max (C (α / 2)) C₁, α / 2, hCα.trans (le_max_left _ _), hα₀, ?_, ?_⟩
  · intro t ht x y
    refine (abs_green_le hE hα₀Λ ht x y).trans ?_
    gcongr
    exact le_max_left _ _
  · intro t ht x y r hr
    have h := gradY_cylinder_le hE hα₀ h01 hα ht x y hr
    rw [euclideanSq_sub_comm_w y x] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hT : 0 ≤ t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t)) := by
      positivity
    calc 2 * Real.sqrt ((3 / 2) ^ d) * (C α * (3 / 4) ^ (-(d : ℝ) / 2)) *
          Real.exp (9 * (α * (α / 2) / (α - α / 2)) / 16) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t))
        = C₁ * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t))) := by
          rw [hC₁]; ring
      _ ≤ max (C (α / 2)) C₁ *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 2) * euclideanSq (x - y) / (4 * t))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hT
      _ = _ := by ring

/-- **The superposition identity**: for every `t > 0` and `y`, for almost every `x`,
`∇ₓP(t, x, y)_i = ∫ ∇ₓP(t/2, x, ξ)_i P(t/2, ξ, y) dξ` (semigroup identity of `∇_yP` at the Dirac
mass `t/2`, and the symmetry of `P`). -/
theorem gradX_ae_eq_superposed (hE : ∀ y, E8Column β C a y (u y) (Du y)) (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (y : Vec d) (i : Fin d) :
    ∀ᵐ x : Vec d, gradX u t x y i = superposedGradX u i (x, t) y := by
  obtain ⟨C₀, α₀, hC₀, hα₀, hGa, hB⟩ := semigroup_hyps hE hd
  have hG := isParabolicGreenFunction_green hE
  have hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (green u t x) (gradY u t x) :=
    fun t ht x => hasWeakGradient_gradY hE ht x
  have hm := measurable_gradY hE
  set s := t / 2 with hsdef
  have hs : 0 < s := by positivity
  have hts : 0 < t - s := by rw [hsdef]; linarith
  have hst : s < t := by rw [hsdef]; linarith
  have hν : ∀ᵐ s' ∂(Measure.dirac s), s' ∈ Ioo 0 t :=
    (ae_dirac_iff measurableSet_Ioo).2 ⟨hs, hst⟩
  have hK : Measurable (fun p : ℝ × Vec d =>
      SemigroupRegularity.greenPos (green u) (t - p.1) y p.2) :=
    (SemigroupRegularity.measurable_greenPos hG.continuousOn).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hc : Continuous (euclideanNorm : Vec d → ℝ) := continuous_euclideanNorm'
  have hD : Measurable
      (fun p : ℝ × Vec d => ∫⁻ w, ENNReal.ofReal (euclideanNorm (gradY u p.1 p.2 w))) :=
    (ENNReal.measurable_ofReal.comp (hc.measurable.comp
      (measurable_gradY_comp hE (f := fun q : (ℝ × Vec d) × Vec d => (q.1.1, q.1.2, q.2))
        (by fun_prop)))).lintegral_prod_right'
  have hfin : ∫⁻ p : ℝ × Vec d, ‖SemigroupRegularity.greenPos (green u) (t - p.1) y p.2‖ₑ *
      (∫⁻ w, ENNReal.ofReal (euclideanNorm (gradY u p.1 p.2 w)))
        ∂((Measure.dirac s).prod volume) < ⊤ := by
    have hKD : Measurable (fun p : ℝ × Vec d =>
        ‖SemigroupRegularity.greenPos (green u) (t - p.1) y p.2‖ₑ *
          ∫⁻ w, ENNReal.ofReal (euclideanNorm (gradY u p.1 p.2 w))) := hK.enorm.mul hD
    rw [lintegral_prod _ hKD.aemeasurable, lintegral_dirac]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_ :
      _ ≤ ∫⁻ z, ‖green u (t - s) y z‖ₑ *
        ENNReal.ofReal (SemigroupRegularity.gradYBound d C₀ α₀ s)) ?_
    · show ‖SemigroupRegularity.greenPos (green u) (t - s) y z‖ₑ * _ ≤ _
      rw [SemigroupRegularity.greenPos_of_pos hts]
      gcongr
      exact SemigroupRegularity.lintegral_gradY_le hG hY hm hGa hB hC₀ hα₀ hs z
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      simp_rw [Real.enorm_eq_ofReal_abs]
      rw [hG.mass_snd _ hts y, one_mul]
      exact ENNReal.ofReal_lt_top
  have hsup := SemigroupRegularity.gradY_ae_eq_superposition hG hY hm hGa hC₀ hα₀.le ht y hν hfin
  filter_upwards [hsup] with x hx
  have hx' := congrFun hx i
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left s).integral_map] at hx'
  show gradY u t y x i = ∫ ξ, gradY u (t / 2) ξ x i * green u (t / 2) ξ y
  rw [hx']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show SemigroupRegularity.greenPos (green u) (t - s) y ξ * gradY u s ξ x i =
    gradY u (t / 2) ξ x i * green u (t / 2) ξ y
  rw [SemigroupRegularity.greenPos_of_pos hts, show t - s = t / 2 by rw [hsdef]; ring,
    green_symm (fun y => (hE y).isGreenColumn) (by positivity) y ξ, mul_comm]

/-- **The mixed weak derivative for fixed `(x, t)`**: if `ξ ↦ ∇ₓP(t/2, x, ξ)` is integrable and
`∇ₓP(t, x, ·)_i` is the superposition almost everywhere, then `D2(t, x, ·)_i` is its weak
gradient. -/
theorem hasWeakGradient_D2_of (hE : ∀ y, E8Column β C a y (u y) (Du y)) (hd : 0 < d) {t : ℝ}
    (ht : 0 < t) (x : Vec d) (i : Fin d)
    (hL : ∫⁻ ξ, ENNReal.ofReal (euclideanNorm (gradY u (t / 2) ξ x)) < ⊤)
    (hS : ∀ᵐ y, gradX u t x y i = superposedGradX u i (x, t) y) :
    HasWeakGradient univ (fun y => gradX u t x y i) (fun y => D2 u t x y i) := by
  obtain ⟨C₀, α₀, hC₀, hα₀, hGa, hB⟩ := semigroup_hyps hE hd
  have hG := isParabolicGreenFunction_green hE
  have hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (green u t x) (gradY u t x) :=
    fun t ht x => hasWeakGradient_gradY hE ht x
  have hm := measurable_gradY hE
  have hs : 0 < t / 2 := by positivity
  obtain ⟨C', α', hC', hα', hG'⟩ := exists_gauss hE
  have hP := measurable_green (fun y => (hE y).isGreenColumn) hC' hα' hG'
  have hKm : Measurable (fun ξ => gradY u (t / 2) ξ x i) :=
    (measurable_pi_apply i).comp
      (measurable_gradY_comp hE (f := fun ξ : Vec d => (t / 2, ξ, x)) (by fun_prop))
  have hF : Measurable (fun q : Vec d × Vec d => green u (t / 2) q.1 q.2) :=
    hP.comp (f := fun q : Vec d × Vec d => (t / 2, q.1, q.2)) (by fun_prop)
  have hDF : Measurable (fun q : Vec d × Vec d => gradY u (t / 2) q.1 q.2) :=
    measurable_gradY_comp hE (f := fun q : Vec d × Vec d => (t / 2, q.1, q.2)) (by fun_prop)
  have hKle : ∀ ξ, ‖gradY u (t / 2) ξ x i‖ₑ ≤
      ENNReal.ofReal (euclideanNorm (gradY u (t / 2) ξ x)) := fun ξ => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le_euclideanNorm_w _ i)
  have hKF : ∫⁻ ξ, ‖gradY u (t / 2) ξ x i‖ₑ * (∫⁻ y, ‖green u (t / 2) ξ y‖ₑ) < ⊤ := by
    have e : ∀ ξ, ∫⁻ y, ‖green u (t / 2) ξ y‖ₑ = 1 := fun ξ => by
      simp_rw [Real.enorm_eq_ofReal_abs]
      exact hG.mass_snd _ hs ξ
    simp_rw [e, mul_one]
    exact lt_of_le_of_lt (lintegral_mono hKle) hL
  have hKDF : ∫⁻ ξ, ‖gradY u (t / 2) ξ x i‖ₑ *
      (∫⁻ y, ENNReal.ofReal (euclideanNorm (gradY u (t / 2) ξ y))) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ξ => mul_le_mul' (hKle ξ)
      (SemigroupRegularity.lintegral_gradY_le hG hY hm hGa hB hC₀ hα₀ hs ξ)) ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top
  have hsup := SemigroupRegularity.hasWeakGradient_superposition (ρ := volume)
    (K := fun ξ => gradY u (t / 2) ξ x i) (F := fun ξ y => green u (t / 2) ξ y)
    (DF := fun ξ y => gradY u (t / 2) ξ y) hKm hF hDF hKF hKDF
    (Eventually.of_forall fun ξ => hY _ hs ξ)
  exact hasWeakGradient_congr_ae hS hsup

/-- **The first clause of (E.9)**: for almost every `(x, t)` with `t > 0` and every `i`,
`D2(t, x, ·)_i` is the weak gradient of `∇ₓP(t, x, ·)_i`. -/
theorem ae_hasWeakGradient_D2 (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    ∀ᵐ z : Vec d × ℝ, 0 < z.2 → ∀ i : Fin d,
      HasWeakGradient univ (fun y => gradX u z.2 z.1 y i) (fun y => D2 u z.2 z.1 y i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Eventually.of_forall fun z _ i => i.elim0
  obtain ⟨C', α', hC', hα', hG'⟩ := exists_gauss hE
  have hP := measurable_green (fun y => (hE y).isGreenColumn) hC' hα' hG'
  have hc : Continuous (euclideanNorm : Vec d → ℝ) := continuous_euclideanNorm'
  -- the measurable good set
  set Φ : Vec d × ℝ → ℝ≥0∞ := fun z =>
    ∫⁻ ξ, ENNReal.ofReal (euclideanNorm (gradY u (z.2 / 2) ξ z.1)) with hΦ
  have hΦm : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp (hc.measurable.comp
      (measurable_gradY_comp hE (f := fun q : (Vec d × ℝ) × Vec d => (q.1.2 / 2, q.2, q.1.1))
        (by fun_prop)))).lintegral_prod_right'
  have hSm : ∀ i, Measurable (fun q : (Vec d × ℝ) × Vec d => superposedGradX u i q.1 q.2) := by
    intro i
    have hf : Measurable (fun p : ((Vec d × ℝ) × Vec d) × Vec d =>
        gradX u (p.1.1.2 / 2) p.1.1.1 p.2 i * green u (p.1.1.2 / 2) p.2 p.1.2) :=
      ((measurable_pi_apply i).comp (measurable_gradY_comp hE
        (f := fun p : ((Vec d × ℝ) × Vec d) × Vec d => (p.1.1.2 / 2, p.2, p.1.1.1))
        (by fun_prop))).mul
        (hP.comp (f := fun p : ((Vec d × ℝ) × Vec d) × Vec d => (p.1.1.2 / 2, p.2, p.1.2))
          (by fun_prop))
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hXm : ∀ i, Measurable (fun q : (Vec d × ℝ) × Vec d => gradX u q.1.2 q.1.1 q.2 i) :=
    fun i => (measurable_pi_apply i).comp (measurable_gradY_comp hE
      (f := fun q : (Vec d × ℝ) × Vec d => (q.1.2, q.2, q.1.1)) (by fun_prop))
  set N : Fin d → Set ((Vec d × ℝ) × Vec d) := fun i =>
    {q | gradX u q.1.2 q.1.1 q.2 i ≠ superposedGradX u i q.1 q.2} with hN
  have hNm : ∀ i, MeasurableSet (N i) := fun i =>
    (measurableSet_eq_fun (hXm i) (hSm i)).compl
  set Gd : Set (Vec d × ℝ) := {z | Φ z < ⊤} ∩
    ⋂ i, {z | volume (Prod.mk z ⁻¹' N i) = 0} with hGd
  have hGdm : MeasurableSet Gd :=
    (measurableSet_lt hΦm measurable_const).inter (MeasurableSet.iInter fun i =>
      (measurable_measure_prodMk_left (hNm i)) (measurableSet_singleton 0))
  -- the good set gives the weak gradient
  have hgood : ∀ z ∈ Gd, 0 < z.2 → ∀ i : Fin d,
      HasWeakGradient univ (fun y => gradX u z.2 z.1 y i) (fun y => D2 u z.2 z.1 y i) := by
    intro z hz hz2 i
    refine hasWeakGradient_D2_of hE hd hz2 z.1 i hz.1 ?_
    have h0 : volume (Prod.mk z ⁻¹' N i) = 0 := Set.mem_iInter.1 hz.2 i
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) h0
    exact hy
  -- every time slice is good almost everywhere
  have hslice : ∀ t : ℝ, 0 < t → ∀ᵐ x : Vec d, (x, t) ∈ Gd := by
    intro t ht
    have h1 := ae_lintegral_pole_lt_top hE hd ht
    have h2 : ∀ i, ∀ᵐ x : Vec d, ∀ᵐ y : Vec d, gradX u t x y i = superposedGradX u i (x, t) y := by
      intro i
      have hmeas : MeasurableSet {q : Vec d × Vec d |
          gradX u t q.2 q.1 i = superposedGradX u i (q.2, t) q.1} :=
        measurableSet_eq_fun ((hXm i).comp (f := fun q : Vec d × Vec d => ((q.2, t), q.1))
          (by fun_prop)) ((hSm i).comp (f := fun q : Vec d × Vec d => ((q.2, t), q.1))
          (by fun_prop))
      exact (Measure.ae_ae_comm hmeas).1
        (Eventually.of_forall fun y => gradX_ae_eq_superposed hE hd ht y i)
    filter_upwards [h1, ae_all_iff.2 h2] with x hx1 hx2
    refine ⟨hx1, Set.mem_iInter.2 fun i => ?_⟩
    show volume (Prod.mk (x, t) ⁻¹' N i) = 0
    have := hx2 i
    rw [ae_iff] at this
    exact this
  -- from the slices to almost every `(x, t)`
  have hset : MeasurableSet {z : Vec d × ℝ | 0 < z.2 → z ∈ Gd} := by
    have e : {z : Vec d × ℝ | 0 < z.2 → z ∈ Gd} = {z | 0 < z.2}ᶜ ∪ Gd := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact (measurableSet_lt measurable_const measurable_snd).compl.union hGdm
  have hall : ∀ᵐ z : Vec d × ℝ, 0 < z.2 → z ∈ Gd := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset,
      Measure.ae_ae_comm (p := fun x t => 0 < (x, t).2 → (x, t) ∈ Gd) hset]
    refine Eventually.of_forall fun t => ?_
    by_cases ht : 0 < t
    · filter_upwards [hslice t ht] with x hx using fun _ => hx
    · exact Eventually.of_forall fun x h => absurd h ht
  filter_upwards [hall] with z hz hz2 using hgood z (hz hz2) hz2

end PropositionE1

end QSH
