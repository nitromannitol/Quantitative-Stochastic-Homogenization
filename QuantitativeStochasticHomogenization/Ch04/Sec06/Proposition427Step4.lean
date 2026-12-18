import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandom4
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandomH

/-!
# Proposition 4.27, Step 4 in the metric of `ā`: (4.159^ā) as a random bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 4 (p. 185), `d = 2`, in the coordinates `x = Q y` of the
gap erratum E-4.27-S6 (items 2-3), with the partition of `Proposition427StepsRandom2.lean` (the
printed `A_k`: `a = 1/16`, `b = 1`) and (4.154^ā) at the scale `r2^k` (E-4.154-scale).

"By (4.150), (4.151), (4.154), (4.157) and the triangle inequality":

* the left side of (4.150^ā) is integrable and is the sum of its dyadic pieces,
  `∫ ā∇H^ā · ∇φ_e = Σ_k ∫ η_k^ā ā∇H^ā · ∇φ_e` (`p427_integrable_heatField_dot`,
  `p427_hasSum_partCutoff_integral`, by (4.151) and dominated convergence);
* the tail `k > k*` of (4.154^ā): `Σ_{j ≥ 0} |∫ η_{k*+1+j}^ā ā∇H^ā · ∇φ_e| = O_s(θ)` for
  `R ≤ r2^{k*}`, from `O_s(θ exp(−c4^{j+1}))` per term and Lemma A.4 on `ℕ` (`p427_step4_tail`);
* (4.159^ā): `|∫ ā∇H^ā · ∇φ_e − Σ_{k=1}^{k*} Y_k| = O_s(θ)`,
  `Y_k = ∫ η_k^ā ā∇G^ā · ∇φ_e`, for `R ≤ r2^{k*} ≤ 2R`, from the ball term (`k = 0`), Step 3
  (`k = 1, …, k*`) and the tail (`p427_step4_random`).

(4.150^ā) itself is applied by the consumer: `p427_ae_formula_4_150` (same frame) turns the left
side of (4.159^ā) into `∫ ā∇H^ā · ∇φ_e`; the frame hypotheses here are those of
`p427_ae_formula_4_150`. The `_of_field` forms (helpers for Proposition 6.2) replace the
corrector gradient by a field `F`.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The pieces of the partition -/

theorem p427_partCutoff_mem (r : ℝ) (k : ℕ) (v : ℝ) :
    0 ≤ p427PartCutoff r k v ∧ p427PartCutoff r k v ≤ 1 := by
  cases k with
  | zero => exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  | succ k => exact ⟨p427PartProfile_props.2.2.2.1 _, p427PartProfile_props.2.2.2.2.1 _⟩

theorem contDiff_p427PartCutoff (r : ℝ) (k : ℕ) : ContDiff ℝ ∞ (p427PartCutoff r k) := by
  cases k with
  | zero => exact contDiff_p427PartChi.comp (contDiff_id.div_const _)
  | succ k => exact contDiff_p427PartProfile.comp (contDiff_id.div_const _)

theorem p427_continuous_partCutoff (Q : Mat d) (r : ℝ) (k : ℕ) :
    Continuous (p427Cutoff Q (p427PartCutoff r k)) :=
  (contDiff_p427PartCutoff r k).continuous.comp (contDiff_p427Quad Q).continuous

theorem p427_measurable_cutoff (Q : Mat d) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    Measurable (p427Cutoff Q η) :=
  (hη.continuous.comp (contDiff_p427Quad Q).continuous).measurable

theorem p427_integrable_partCutoff_mul (Q : Mat d) (r : ℝ) (k : ℕ) {f : Vec d → ℝ}
    (hf : Integrable f) : Integrable fun x => p427Cutoff Q (p427PartCutoff r k) x * f x :=
  hf.bdd_mul (c := 1) (p427_continuous_partCutoff Q r k).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      show ‖p427PartCutoff r k (p427Quad Q x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (p427_partCutoff_mem r k _).1]
      exact (p427_partCutoff_mem r k _).2)

/-- The piece `η_{k+1}` vanishes for `v < (r2^{k+1})²/16` and for `v ≥ (r2^{k+1})²` (the printed
`A_{k+1}`). -/
theorem p427_partCutoff_succ_eq_zero (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∀ v, v < (r * 2 ^ (k + 1)) ^ 2 / 16 → p427PartCutoff r (k + 1) v = 0) ∧
      ∀ v, (r * 2 ^ (k + 1)) ^ 2 ≤ v → p427PartCutoff r (k + 1) v = 0 := by
  obtain ⟨-, h0, h1, -, -, -, -⟩ := p427PartProfile_props
  have hρ : 0 < (r * 2 ^ (k + 1)) ^ 2 := by positivity
  refine ⟨fun v hv => h0 _ ?_, fun v hv => h1 _ ?_⟩
  · rw [div_lt_iff₀ hρ]
    linarith
  · rw [le_div_iff₀ hρ]
    linarith

/-- Departure from the printed proof (erratum E-4.27-S6), Step 4: (4.151) under the integral. For `r > 0` and an
integrable `f`, `Σ_k ∫ η_k^ā f = ∫ f` (absolutely convergent): `0 ≤ η_k^ā`, `Σ_k η_k^ā ≡ 1`
(`p427_tsum_partCutoff_eq_one`) and dominated convergence with the majorant `|f|`. -/
theorem p427_hasSum_partCutoff_integral (Q : Mat d) {r : ℝ} (hr : 0 < r) {f : Vec d → ℝ}
    (hf : Integrable f) :
    HasSum (fun k => ∫ x, p427Cutoff Q (p427PartCutoff r k) x * f x) (∫ x, f x) := by
  set η : ℕ → Vec d → ℝ := fun k => p427Cutoff Q (p427PartCutoff r k) with hη
  have h0 : ∀ k x, 0 ≤ η k x := fun k x => (p427_partCutoff_mem r k _).1
  have h1 : ∀ x, HasSum (fun k => η k x) 1 := fun x => by
    have h := p427_tsum_partCutoff_eq_one Q hr x
    have hs : Summable fun k => η k x := by
      by_contra hn
      rw [tsum_eq_zero_of_not_summable hn] at h
      exact zero_ne_one h
    rw [← h]
    exact hs.hasSum
  have hint : ∀ k, Integrable fun x => η k x * f x := fun k =>
    p427_integrable_partCutoff_mul Q r k hf
  have hpart : ∀ n x, ∑ k ∈ Finset.range n, η k x ≤ 1 := fun n x =>
    (h1 x).summable.sum_le_tsum _ (fun k _ => h0 k x) |>.trans_eq (h1 x).tsum_eq
  -- the partial sums converge by dominated convergence
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, ∫ x, η k x * f x) atTop
      (𝓝 (∫ x, f x)) := by
    have e : ∀ n, ∑ k ∈ Finset.range n, ∫ x, η k x * f x =
        ∫ x, ∑ k ∈ Finset.range n, η k x * f x := fun n =>
      (integral_finsetSum _ fun k _ => hint k).symm
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => (integrable_finsetSum _ fun k _ => hint k).aestronglyMeasurable) hf.abs
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, ← Finset.sum_mul, abs_mul,
        abs_of_nonneg (Finset.sum_nonneg fun k _ => h0 k x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hpart n x)
    · simpa only [one_mul] using ((h1 x).mul_right (f x)).tendsto_sum_nat
  -- absolute summability: `|∫ η_k f| ≤ ∫ η_k |f|`, `Σ_{k<n} ∫ η_k |f| ≤ ∫ |f|`
  have hint' : ∀ k, Integrable fun x => η k x * |f x| := fun k =>
    p427_integrable_partCutoff_mul Q r k hf.abs
  have hb : Summable fun k => ∫ x, η k x * |f x| := by
    refine summable_of_sum_range_le (c := ∫ x, |f x|)
      (fun k => integral_nonneg fun x => mul_nonneg (h0 k x) (abs_nonneg _)) fun n => ?_
    rw [← integral_finsetSum _ fun k _ => hint' k]
    refine integral_mono (integrable_finsetSum _ fun k _ => hint' k) hf.abs fun x => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hpart n x)
  have hs : Summable fun k => ∫ x, η k x * f x := by
    refine hb.of_norm_bounded fun k => ?_
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Eventually.of_forall fun x => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 k x)]
  have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim
  rw [← heq]
  exact hs.hasSum

/-! ## Integrability of the two fields -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the integrand of (4.150^ā) is integrable. For a
frame `U ā v = λ ⊙ U v` with `1 ≤ λ_k ≤ Λ`, `Q = Uᵀ diag(√λ)`, `0 < r ≤ R` and a field `g` with
Gaussian integrable components, `ā∇H^ā · g` is integrable: it is the frame field of
`p427_heatField_eq` paired with `Ug`, integrable by the Fubini step
`p427_integral_heatGrad_swap`. -/
theorem p427_integrable_heatField_dot {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {A : Mat d}
    (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) {g : Vec d → Vec d} (hg : ∀ k, GaussianIntegrable (fun y => g y k)) :
    Integrable fun y =>
      dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y) (g y) := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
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
  refine (integrable_finsetSum Finset.univ fun m _ =>
    ((hsw m).1.const_mul (p427HeatBeta lam r R m))).neg.congr
      (Eventually.of_forall fun y => ?_)
  simp only [Pi.neg_apply, hdot y]

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: for a profile `η̂` vanishing on `(-∞, a)`,
`a > 0`, and on `[b, ∞)`, and a locally integrable field `g`, `η̂^ā ā∇G^ā · g` is integrable:
it is `Σ_j (ā∇Ψ)_j g_j` (`coordinateDerivative_p427Psi_eq`) with `ā∇Ψ` smooth with compact
support (`isSpatialTest_p427Psi`, `p427_testField_props`). -/
theorem p427_integrable_cutoff_green_dot {Q : Mat 2} (hQ : IsUnit Q.det) {A : Mat 2} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hA : ∀ i j, |A i j| ≤ Λ) {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0)
    {g : Vec 2 → Vec 2} (hg : ∀ j, LocallyIntegrable fun x => g x j) :
    Integrable fun x => p427Cutoff Q η x * dot (A *ᵥ gradient (p427Green Q) x) (g x) := by
  have hΨ := isSpatialTest_p427Psi hQ ha hη h0 h1
  have hprops := fun j => p427_testField_props hΛ hA hΨ j
  have hint : ∀ j, Integrable fun x => p427TestField A (p427Psi Q η b) j x * g x j :=
    fun j => ((hg j).integrable_smul_right_of_hasCompactSupport (hprops j).1.continuous
      (hprops j).2.1).congr (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
  refine (integrable_finsetSum Finset.univ fun j _ => hint j).congr
    (Eventually.of_forall fun x => ?_)
  simp only [p427TestField, coordinateDerivative_p427Psi_eq Q ha hη h0, dot, Matrix.mulVec,
    dotProduct, gradient, Fin.sum_univ_two]
  ring

/-- `w ↦ ∫ c · (F · G(w))` is measurable for measurable `c`, `F` and a jointly measurable random
field `G`. -/
theorem p427_measurable_integral_dot_of_field {Λ : ℝ} {G : CoefficientField d Λ → Vec d → Vec d}
    (hG : Measurable fun p : CoefficientField d Λ × Vec d => G p.1 p.2) {c : Vec d → ℝ}
    {F : Vec d → Vec d} (hc : Measurable c) (hF : Measurable F) :
    Measurable fun w => ∫ x, c x * dot (F x) (G w x) := by
  have h : Measurable fun p : CoefficientField d Λ × Vec d =>
      c p.2 * dot (F p.2) (G p.1 p.2) := by
    refine (hc.comp measurable_snd).mul ?_
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hF.comp measurable_snd)).mul
        ((measurable_pi_apply i).comp hG)
  exact (h.stronglyMeasurable.integral_prod_right').measurable

/-- `w ↦ ∫ c · (F · ∇φ_e(w))` is measurable for measurable `c` and `F`. -/
theorem p427_measurable_integral_dot {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}
    (φ : Corrector P e) {c : Vec d → ℝ} {F : Vec d → Vec d} (hc : Measurable c)
    (hF : Measurable F) : Measurable fun w => ∫ x, c x * dot (F x) (φ.grad w x) :=
  p427_measurable_integral_dot_of_field φ.measurable_grad hc hF

/-- A Gaussian integrable function is locally integrable: the heat kernel `Φ(1, ·)` is bounded
below on compact sets. -/
theorem p427_locallyIntegrable_of_gaussianIntegrable {f : Vec d → ℝ}
    (hf : GaussianIntegrable f) : LocallyIntegrable f := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  have hkc := GaussianIntegrable.continuous_heatKernel_comp_sub (d := d) 1 0
  have hkpos : ∀ y : Vec d, 0 < euclideanHeatKernel 1 (0 - y) := fun y =>
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  obtain ⟨y₀, -, hy₀⟩ := hK.exists_isMinOn hne hkc.continuousOn
  refine (((hf.2 1 one_pos 0).integrableOn (s := K)).const_mul
    (euclideanHeatKernel 1 (0 - y₀))⁻¹).mono' hf.1.restrict ?_
  refine (ae_restrict_iff' hK.isClosed.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
  rw [Real.norm_eq_abs, le_inv_mul_iff₀ (hkpos y₀)]
  exact mul_le_mul_of_nonneg_right (hy₀ hy) (abs_nonneg _)

theorem p427_measurable_mulVec_gradient (A : Mat d) (f : Vec d → ℝ) :
    Measurable fun x => A *ᵥ gradient f x :=
  (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable.comp
    (measurable_pi_iff.mpr fun _ => measurable_fderiv_apply_const ℝ _ _)

/-! ## The tail `k > k*` -/

/-- (HF2) for the corrector gradient. -/
theorem p427_ae_gaussianIntegrable_grad {Λ : ℝ} (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField 2 Λ)}
    [IsProbabilityMeasure P] {e : Vec 2} (φ : Corrector P e) :
    ∀ᵐ w ∂P, ∀ k, GaussianIntegrable (fun x => φ.grad w x k) := by
  filter_upwards [Corrector.ae_heatCalculusData hΛ φ] with w hw k
  exact ⟨hw.aestronglyMeasurable_grad k, fun t ht x => hw.integrable_grad t ht x k⟩

/-- Lemma A.4 on `ℕ` for almost surely measurable variables (`osBound_tsum_nat`). -/
theorem p427_aeOsBound_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {θ : ℕ → ℝ} {s : ℝ} (hX0 : ∀ n t, 0 ≤ X n t)
    (hθ : Summable θ) (hX : ∀ n, AEOsBound P (X n) s (θ n)) :
    AEOsBound P (fun t => ∑' n, X n t) s (averageConstant s * ∑' n, θ n) := by
  choose Y hXY hY using fun n => (hX n).exists_osBound
  have h := (osBound_tsum_nat (X := fun n t => max (Y n t) 0) (fun n t => le_max_right _ _)
    hθ fun n => (hY n).max_zero).2
  refine h.aeOsBound_of_ae_eq ?_
  filter_upwards [ae_all_iff.mpr hXY] with t ht
  refine tsum_congr fun n => ?_
  rw [← ht n, max_eq_left (hX0 n t)]

/-- Departure from the printed proof (errata E-4.27-S6, items 2-3, and E-4.154-scale), Step 4
(p. 185), for a field `F`
(helper for Proposition 6.2): `p427_step4_tail` with the corrector gradient replaced by a
random field `F` satisfying the conclusion of `p427_step2_field` (at a constant `C₀`) and almost
surely Gaussian integrable components. `θ` depends on `s, Λ, K, C₀` only. -/
theorem p427_step4_tail_of_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (K : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (F : CoefficientField 2 Λ → Vec 2 → Vec 2),
        (∀ L : ℝ, 1 ≤ L → ∀ g : Vec 2 → Vec 2,
          (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) → ∀ N : ℝ, 0 < N →
          (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * F w x j|) s (C₀ * L ^ 3 * N)) →
        (∀ᵐ w ∂P, ∀ k, GaussianIntegrable (fun x => F w x k)) →
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) → ∀ Q : Mat 2,
      Q = p427FrameRoot U lam → IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ kstar →
        (∀ᵐ w ∂P, Integrable (fun x => dot (S.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) (F w x)) ∧
          HasSum (fun k => ∫ x, p427Cutoff Q (p427PartCutoff r k) x * dot (S.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) (F w x))
            (∫ x, dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x) (F w x))) ∧
        AEOsBound P (fun w => ∑' j, |∫ x, p427Cutoff Q (p427PartCutoff r (j + (kstar + 1))) x *
          dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x) (F w x)|) s θ := by
  obtain ⟨hη, h0, h1, -, -, -, -⟩ := p427PartProfile_props
  obtain ⟨θ₁, c, hθ₁, hc, hH⟩ := p427_step2_heat_term_of_field (s := s) hΛ
    (by norm_num : (0 : ℝ) < 1 / 16) hη h0 h1 K hC₀
  set q : ℝ := Real.exp (-c) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable fun j : ℕ => θ₁ * q ^ (j + 1) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (θ₁ * q)).congr fun j => by ring
  refine ⟨averageConstant s * ∑' j : ℕ, θ₁ * q ^ (j + 1),
    mul_pos ((zero_lt_one).trans_le (one_le_averageConstant s))
      (hsum.tsum_pos (fun j => by positivity) 0 (by positivity)), ?_⟩
  intro P hP S F hF hF2 U lam hU hlam hA Q hQdef hQ hQ1 hQK hQiK r R kstar hr hrR hRk
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  have hR0 : 0 < R := hr0.trans_le hrR
  refine ⟨?_, ?_⟩
  · filter_upwards [hF2] with w hw
    have hi := p427_integrable_heatField_dot hU hΛ.le hlam hA hr0 hrR (g := F w) hw
    rw [← hQdef] at hi
    exact ⟨hi, p427_hasSum_partCutoff_integral Q hr0 hi⟩
  refine p427_aeOsBound_tsum (fun j w => abs_nonneg _) hsum fun j => ?_
  set ρ : ℝ := r * 2 ^ (j + kstar + 1) with hρ
  have h2j : (2 : ℝ) ^ (j + 1) ≤ ρ / R := by
    rw [le_div_iff₀ hR0, hρ]
    calc (2 : ℝ) ^ (j + 1) * R ≤ 2 ^ (j + 1) * (r * 2 ^ kstar) :=
          mul_le_mul_of_nonneg_left hRk (by positivity)
      _ = r * 2 ^ (j + kstar + 1) := by ring
  have hρ1 : 1 ≤ ρ := by
    rw [hρ]
    exact one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (by norm_num))
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (ρ / R) ^ 2 := by
    have h1' : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    have hn : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast (j + 1).lt_two_pow_self.le
    nlinarith
  have h := hH P hP S F hF Q hQ hQ1 hQK hQiK r R hr0 hrR ρ hρ1
  refine h.mono_scale (mul_le_mul_of_nonneg_left ?_ hθ₁.le)
  rw [hq, ← Real.exp_nat_mul, Real.exp_le_exp]
  nlinarith

/-- Departure from the printed proof (errata E-4.27-S6, items 2-3, and E-4.154-scale), Step 4
(p. 185): **the dyadic sum of
(4.150^ā) and its tail `k > k*`**. For `s ∈ (0, 2)` there is `θ(s, Λ, K)` such that for every
law, datum `S`, `|e| ≤ 1`, frame `U ā v = λ ⊙ U v` (`1 ≤ λ_k ≤ Λ`) with `Q = Uᵀ diag(√λ)`,
`|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, `1 ≤ r ≤ R ≤ r2^{k*}`: almost surely `ā∇H^ā · ∇φ_e` is integrable
and `∫ ā∇H^ā · ∇φ_e = Σ_k ∫ η_k^ā ā∇H^ā · ∇φ_e` ((4.151), `p427_hasSum_partCutoff_integral`),
and `Σ_{j≥0} |∫ η_{k*+1+j}^ā ā∇H^ā · ∇φ_e| = O_s(θ)` (correctors of `S.doubleHalf`).
Proof of the tail: (4.154^ā) at `ρ = r2^{k*+1+j} ≥ 2^{j+1}R` (`p427_step2_heat_term`) gives
`O_s(θ₁ exp(−c(ρ/R)²)) ≤ O_s(θ₁ e^{−c(j+1)})`, summable; Lemma A.4 on `ℕ`. -/
theorem p427_step4_tail {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 →
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) → ∀ Q : Mat 2,
      Q = p427FrameRoot U lam → IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ kstar →
        (∀ᵐ w ∂P, Integrable (fun x => dot (S.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) ((S.doubleHalf.corrector e).grad w x)) ∧
          HasSum (fun k => ∫ x, p427Cutoff Q (p427PartCutoff r k) x * dot (S.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) ((S.doubleHalf.corrector e).grad w x))
            (∫ x, dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
              ((S.doubleHalf.corrector e).grad w x))) ∧
        AEOsBound P (fun w => ∑' j, |∫ x, p427Cutoff Q (p427PartCutoff r (j + (kstar + 1))) x *
          dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
            ((S.doubleHalf.corrector e).grad w x)|) s θ := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step4_tail_of_field (s := s) hΛ K hC₀
  refine ⟨θ, hθ, fun P hP S e he => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  exact h P hP S _ (hF P hP S e he) (p427_ae_gaussianIntegrable_grad hΛ.le _)

/-! ## (4.159^ā) -/

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.159^ā) as a random bound for a field
`F`** (helper for Proposition 6.2): `p427_step4_random` with the corrector gradient
replaced by a random field `F` satisfying the conclusion of `p427_step2_field` (at a constant
`C₀`), with almost surely Gaussian integrable components and jointly measurable. `θ` depends on
`s, Λ, K, C₀` only. -/
theorem p427_step4_random_of_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (K : ℝ) {C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (F : CoefficientField 2 Λ → Vec 2 → Vec 2),
        (∀ L : ℝ, 1 ≤ L → ∀ g : Vec 2 → Vec 2,
          (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) → ∀ N : ℝ, 0 < N →
          (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * F w x j|) s (C₀ * L ^ 3 * N)) →
        (∀ᵐ w ∂P, ∀ k, GaussianIntegrable (fun x => F w x k)) →
        Measurable (fun p : CoefficientField 2 Λ × Vec 2 => F p.1 p.2) →
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) → ∀ Q : Mat 2,
      Q = p427FrameRoot U lam → IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ kstar → r * 2 ^ kstar ≤ 2 * R →
        AEOsBound P (fun w => |(∫ x, dot (S.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) (F w x)) -
          ∑ k ∈ Finset.range kstar, ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x) (F w x)|) s θ := by
  obtain ⟨θ₀, hθ₀, hB⟩ := p427_step2_ball_term_of_field (s := s) hΛ K hC₀
  obtain ⟨θ₃, hθ₃, h3⟩ := p427_step3_sum_of_field hΛ hs1 K hC₀
  obtain ⟨θt, hθt, hT⟩ := p427_step4_tail_of_field (s := s) hΛ K hC₀
  refine ⟨θ₀ + θ₃ + θt, by positivity, ?_⟩
  intro P hP S F hF hF2 hF3 U lam hU hlam hA Q hQdef hQ hQ1 hQK hQiK r R kstar hr hrR hRk hk2
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  have hΛ0 : 0 < Λ := by linarith
  have hAb : ∀ i j, |S.homogenized i j| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  obtain ⟨hae, hTail⟩ := hT P hP S F hF hF2 U lam hU hlam hA Q hQdef hQ hQ1 hQK hQiK r R kstar hr
    hrR hRk
  have hsum := ((hB P hP S F hF Q hQ hQ1 hQK hQiK r R hr hrR).add
    (h3 P hP S F hF Q hQ hQ1 hQK hQiK r R kstar hr hrR hk2) hs1).add hTail hs1
  set FH : Vec 2 → Vec 2 := fun x => S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x
    with hFH
  set FG : Vec 2 → Vec 2 := fun x => S.homogenized *ᵥ gradient (p427Green Q) x with hFG
  have hm : Measurable fun w => |(∫ x, dot (FH x) (F w x)) -
      ∑ k ∈ Finset.range kstar, ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
        dot (FG x) (F w x)| := by
    have h1m := p427_measurable_integral_dot_of_field hF3 (c := fun _ => (1 : ℝ)) measurable_const
      (p427_measurable_mulVec_gradient S.homogenized (p427AdaptedHeatPotential Q r R))
    simp only [one_mul] at h1m
    exact (h1m.sub (Finset.measurable_sum _ fun k _ => p427_measurable_integral_dot_of_field hF3
      (p427_continuous_partCutoff Q r (k + 1)).measurable
      (p427_measurable_mulVec_gradient _ _))).abs
  refine hsum.of_le_ae hm.aemeasurable ?_
  filter_upwards [hae, hF2] with w hw hwg
  obtain ⟨hi, hS⟩ := hw
  set a : ℕ → ℝ := fun k => ∫ x, p427Cutoff Q (p427PartCutoff r k) x * dot (FH x) (F w x)
    with ha
  have hloc : ∀ j, LocallyIntegrable fun x => F w x j := fun j =>
    p427_locallyIntegrable_of_gaussianIntegrable (hwg j)
  -- `a_{k+1} − Y_{k+1} = −∫ η_{k+1}^ā ā(∇G^ā − ∇H^ā) · ∇φ_e`
  have hdiff : ∀ k, a (k + 1) - ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
      dot (FG x) (F w x) = -∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
        dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
          gradient (p427AdaptedHeatPotential Q r R) x)) (F w x) := by
    intro k
    obtain ⟨hz0, hz1⟩ := p427_partCutoff_succ_eq_zero r hr0 k
    have hGi := p427_integrable_cutoff_green_dot hQ hΛ0.le hAb (by positivity)
      (contDiff_p427PartCutoff r (k + 1)) hz0 hz1 hloc
    rw [ha, ← integral_sub (p427_integrable_partCutoff_mul Q r (k + 1) hi) hGi, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dot, Matrix.mulVec_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hsa : Summable fun k => |a k| := hS.summable.abs
  have hsplit := hS.summable.sum_add_tsum_nat_add (kstar + 1)
  rw [Finset.sum_range_succ', hS.tsum_eq] at hsplit
  have htail : |∑' j, a (j + (kstar + 1))| ≤ ∑' j, |a (j + (kstar + 1))| := by
    have h := norm_tsum_le_tsum_norm (f := fun j => a (j + (kstar + 1)))
      (by simpa only [Real.norm_eq_abs] using
        (summable_nat_add_iff (kstar + 1)).mpr hsa)
    simpa only [Real.norm_eq_abs] using h
  have hmid : |∑ k ∈ Finset.range kstar,
      (a (k + 1) - ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x * dot (FG x) (F w x))| ≤
      ∑ k ∈ Finset.range kstar, |∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
        dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
          gradient (p427AdaptedHeatPotential Q r R) x)) (F w x)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [hdiff k, abs_neg]
  have e : (∫ x, dot (FH x) (F w x)) - ∑ k ∈ Finset.range kstar,
      ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x * dot (FG x) (F w x) =
      a 0 + ∑ k ∈ Finset.range kstar, (a (k + 1) - ∫ x, p427Cutoff Q
        (p427PartCutoff r (k + 1)) x * dot (FG x) (F w x)) +
        ∑' j, a (j + (kstar + 1)) := by
    rw [← hsplit, Finset.sum_sub_distrib]
    ring
  rw [e]
  have h0 : |a 0| = |∫ x, p427Cutoff Q (p427PartCutoff r 0) x * dot (FH x) (F w x)| := rfl
  calc _ ≤ |a 0| + |∑ k ∈ Finset.range kstar, (a (k + 1) - ∫ x, p427Cutoff Q
          (p427PartCutoff r (k + 1)) x * dot (FG x) (F w x))| +
          |∑' j, a (j + (kstar + 1))| := abs_add_three _ _ _
    _ ≤ _ := add_le_add (add_le_add le_rfl hmid) htail

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.159^ā) as a random bound** (Step 4,
p. 185: "by (4.150), (4.151), (4.154), (4.157) and the triangle inequality"). For
`s ∈ [1, 2)` there is `θ(s, Λ, K)` such that for every law, datum `S`, `|e| ≤ 1`, frame
`U ā v = λ ⊙ U v` (`1 ≤ λ_k ≤ Λ`) with `Q = Uᵀ diag(√λ)`, `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, and
`1 ≤ r ≤ R ≤ r2^{k*} ≤ 2R`,
`|∫ ā∇H^ā · ∇φ_e − Σ_{k=1}^{k*} Y_k| = O_s(θ)`, `Y_k = ∫ η_k^ā ā∇G^ā · ∇φ_e`
(correctors of `S.doubleHalf`). Proof: almost surely `∫ ā∇H^ā · ∇φ_e = Σ_k ∫ η_k^ā ā∇H^ā · ∇φ_e`
(`p427_step4_tail`), so the difference is the `k = 0` term (`p427_step2_ball_term`), plus
`−Σ_{k=1}^{k*} ∫ η_k^ā ā(∇G^ā − ∇H^ā) · ∇φ_e` (`p427_step3_sum`; both fields are integrable,
`p427_integrable_cutoff_green_dot`), plus the tail `k > k*` (`p427_step4_tail`); Lemma A.4.
(4.150^ā) (`p427_ae_formula_4_150`, same frame) turns the left side into that of (4.159^ā); it is
applied by the consumer. -/
theorem p427_step4_random {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 →
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) → ∀ Q : Mat 2,
      Q = p427FrameRoot U lam → IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ kstar → r * 2 ^ kstar ≤ 2 * R →
        AEOsBound P (fun w => |(∫ x, dot (S.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) ((S.doubleHalf.corrector e).grad w x)) -
          ∑ k ∈ Finset.range kstar, ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              ((S.doubleHalf.corrector e).grad w x)|) s θ := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ (by linarith) hs2
  obtain ⟨θ, hθ, h⟩ := p427_step4_random_of_field hΛ hs1 K hC₀
  refine ⟨θ, hθ, fun P hP S e he => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  exact h P hP S _ (hF P hP S e he) (p427_ae_gaussianIntegrable_grad hΛ.le _)
    (S.doubleHalf.corrector e).measurable_grad

end QSH
