import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleFubini
import QuantitativeStochasticHomogenization.AppE.WeakGradientLimit
import QuantitativeStochasticHomogenization.AppE.WeakL2CompactnessSlices

/-!
# Proposition E.1, (E.9): the identities of the difference quotients on slices

Filled gap for AKM.txt 30801-30803 (the identification of the limit of the difference quotients
in the pole, condition 1 of coord-check-c60fix-F1). For a test `φ` in `z` and a test `ψ` in
`(x, s)`:

* for fixed `(x, s)`, `∫ ∇_z wᵢʰ φ = -∫ D_h^{x_i}P ∂φ` (`integral_poleQuotGrad_mul`: the weak
  gradients of `P(s, x + h eᵢ, ·)` and `P(s, x, ·)`);
* for fixed `(z, s)`, `∫ D_h^{x_i}P ψ dx = -∫ P D_{-h}^{x_i}ψ dx`
  (`integral_differenceQuotient_green_mul`: the discrete integration by parts);
* for fixed `(z, s)`, `∫ P ∂_{x_i}ψ dx = -∫ ∂_{x_i}P ψ dx` (`integral_green_mul_deriv`: the weak
  gradient of `P(s, ·, z)`, by (E.3));
* `D_{-h}^{x_i}ψ → ∂_{x_i}ψ` boundedly (`abs_differenceQuotient_le`,
  `tendsto_differenceQuotient`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

open WeakL2Interface WeakGradientLimit WeakL2Slices

variable {d : ℕ} {Λ : ℝ} {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}
  {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-! ### Tests -/

/-- `tsupport ∂ⱼφ ⊆ tsupport φ`. -/
theorem tsupport_coordinateDerivative_subset (φ : Vec d → ℝ) (j : Fin d) :
    tsupport (coordinateDerivative j φ) ⊆ tsupport φ := by
  show tsupport ((fun L : Vec d →L[ℝ] ℝ => L (unitVector j)) ∘ fderiv ℝ φ) ⊆ _
  exact (tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector j)) (by simp) _).trans
    (tsupport_fderiv_subset ℝ)

/-- `∂ⱼφ` has compact support. -/
theorem hasCompactSupport_coordinateDerivative {φ : Vec d → ℝ} (hφc : HasCompactSupport φ)
    (j : Fin d) : HasCompactSupport (coordinateDerivative j φ) :=
  hφc.mono' ((subset_tsupport _).trans (tsupport_coordinateDerivative_subset φ j))

/-- A locally integrable function times a continuous function with compact support is
integrable. -/
theorem integrable_mul_of_locallyIntegrable {g b : Vec d → ℝ} (hg : LocallyIntegrable g volume)
    (hb : Continuous b) (hbc : HasCompactSupport b) : Integrable (fun x => g x * b x) :=
  (integrable_mul_of_integrableOn hbc.isCompact (hg.integrableOn_isCompact hbc.isCompact) hb
    subset_rfl).1

/-- A bounded function vanishing outside a set of finite measure is integrable. -/
theorem integrable_of_abs_le_on {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {K : Set X} (hK : MeasurableSet K) (hKμ : μ K ≠ ⊤) {M : ℝ}
    (hM : ∀ x ∈ K, |f x| ≤ M) (h0 : ∀ x ∉ K, f x = 0) : Integrable f μ := by
  have hI : Integrable (K.indicator fun _ => M) μ :=
    (integrableOn_const hKμ).integrable_indicator hK
  refine hI.mono' hf (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, Real.norm_eq_abs]
    exact hM x hx
  · rw [indicator_of_notMem hx, h0 x hx, norm_zero]

/-- A function square integrable on `S` times a bounded function vanishing outside `S`
(`μ S < ∞`) is integrable. -/
theorem integrable_mul_of_lintegral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g b : X → ℝ} {S : Set X} (hSμ : μ S ≠ ⊤)
    (hg : AEStronglyMeasurable g μ) (hg2 : ∫⁻ x in S, ENNReal.ofReal (g x ^ 2) ∂μ ≠ ⊤)
    (hb : AEStronglyMeasurable b μ) {M : ℝ} (hbM : ∀ x, |b x| ≤ M) (hb0 : ∀ x ∉ S, b x = 0) :
    Integrable (fun x => g x * b x) μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSμ
  have hL : MemLp g 2 (μ.restrict S) := by
    rw [lintegral_ofReal_sq_eq hg.restrict] at hg2
    exact lt_top_iff_ne_top.2 fun h => hg2 (by rw [h]; rfl)
  have hgi : IntegrableOn g S μ := hL.integrable one_le_two
  have hon : IntegrableOn (fun x => g x * b x) S μ :=
    hgi.mul_bdd hb.restrict (c := M) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hbM x)
  exact hon.integrable_of_forall_notMem_eq_zero fun x hx => by rw [hb0 x hx, mul_zero]

/-! ### The identities on slices -/

/-- For `s > 0`: `∫ ∂ⱼ_y P(s, p, y) φ(y) dy = -∫ P(s, p, y) ∂ⱼφ(y) dy`, with integrability. -/
theorem integral_gradY_mul (hE : ∀ y, E8Column β C a y (u y) (Du y)) {s : ℝ} (hs : 0 < s)
    (p : Vec d) (j : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun z => gradY u s p z j * φ z) ∧
      Integrable (fun z => green u s p z * coordinateDerivative j φ z) ∧
      ∫ z, gradY u s p z j * φ z = -∫ z, green u s p z * coordinateDerivative j φ z := by
  obtain ⟨h1, h2, h3⟩ := hasWeakGradient_gradY hE hs p j
  refine ⟨integrable_mul_of_locallyIntegrable (locallyIntegrableOn_univ.1 h2) hφ.continuous hφc,
    integrable_mul_of_locallyIntegrable (locallyIntegrableOn_univ.1 h1)
      (WeakGradientLimit.continuous_coordinateDerivative hφ j)
      (hasCompactSupport_coordinateDerivative hφc j), ?_⟩
  have h := h3 φ ⟨hφ, hφc, subset_univ _⟩
  simp only [Measure.restrict_univ] at h
  rw [h, neg_neg]

/-- **The `z`-identity of `∇_z wᵢʰ`** (fixed `(x, s)`, `s > 0`):
`∫ (∇_z wᵢʰ)ⱼ φ c dz = -∫ D_h^{x_i}P(s, ·, z)(x) ∂ⱼφ c dz`. -/
theorem integral_poleQuotGrad_mul (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d)
    (h : ℝ) (x : Vec d) {s : ℝ} (hs : 0 < s) (j : Fin d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (c : ℝ) :
    ∫ z, poleQuotGrad u i h x (z, s) j * (φ z * c) =
      -∫ z, differenceQuotient i h (fun w => green u s w z) x *
        (coordinateDerivative j φ z * c) := by
  obtain ⟨i1, i2, e1⟩ := integral_gradY_mul hE hs (x + h • unitVector i) j hφ hφc
  obtain ⟨i3, i4, e2⟩ := integral_gradY_mul hE hs x j hφ hφc
  have k1 : (fun z => poleQuotGrad u i h x (z, s) j * (φ z * c)) = fun z =>
      (h⁻¹ * c) * (gradY u s (x + h • unitVector i) z j * φ z) -
        (h⁻¹ * c) * (gradY u s x z j * φ z) := by
    funext z
    dsimp only [poleQuotGrad]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have k2 : (fun z => differenceQuotient i h (fun w => green u s w z) x *
      (coordinateDerivative j φ z * c)) = fun z =>
      (h⁻¹ * c) * (green u s (x + h • unitVector i) z * coordinateDerivative j φ z) -
        (h⁻¹ * c) * (green u s x z * coordinateDerivative j φ z) := by
    funext z
    dsimp only [differenceQuotient]
    ring
  rw [k1, k2, integral_sub (i1.const_mul _) (i3.const_mul _),
    integral_sub (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, e1, e2]
  ring

/-- `|P(s, ·, ·)|` is bounded at each time. -/
theorem exists_green_bound (hE : ∀ y, E8Column β C a y (u y) (Du y)) (s : ℝ) :
    ∃ B : ℝ, ∀ x z : Vec d, |green u s x z| ≤ B := by
  obtain ⟨C', -, hC'⟩ := exists_green_le hE
  by_cases hs : 0 < s
  · exact ⟨_, fun x z => hC' s hs x z⟩
  · exact ⟨0, fun x z => by simp [green, hs]⟩

/-- **The discrete integration by parts in the pole** (fixed `(z, s)`):
`∫ D_h^{x_i}P(s, ·, z) (c ψ(·, s)) dx = -∫ P(s, x, z) c D_{-h}^{x_i}ψ(·, s)(x) dx`. -/
theorem integral_differenceQuotient_green_mul (hE : ∀ y, E8Column β C a y (u y) (Du y))
    (i : Fin d) (h : ℝ) (z : Vec d) (s : ℝ) {ψ : Vec d × ℝ → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (c : ℝ) :
    ∫ x, differenceQuotient i h (fun w => green u s w z) x * (c * ψ (x, s)) =
      -∫ x, green u s x z * (c * differenceQuotient i (-h) (fun w => ψ (w, s)) x) := by
  obtain ⟨B, hB⟩ := exists_green_bound hE s
  have hPm : Measurable (fun w => green u s w z) :=
    (measurable_green' hE).comp (f := fun w : Vec d => (s, w, z)) (by fun_prop)
  have hsl := (slice_support (U := univ) (J := univ) hψc (by simp) s).1
  have hgc : Continuous (fun x : Vec d => c * ψ (x, s)) :=
    continuous_const.mul (hψ.comp (continuous_id.prodMk continuous_const))
  have hgi : Integrable (fun x : Vec d => c * ψ (x, s)) :=
    hgc.integrable_of_hasCompactSupport (hsl.mul_left)
  have hgi' : Integrable (fun x : Vec d => c * ψ (x - h • unitVector i, s)) :=
    hgi.comp_sub_right (h • unitVector i)
  have hb : ∀ᵐ x ∂(volume : Measure (Vec d)), ‖green u s x z‖ ≤ B :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x z
  rw [integral_differenceQuotient_mul_eq_neg (hgi.bdd_mul hPm.aestronglyMeasurable hb)
    (hgi'.bdd_mul hPm.aestronglyMeasurable hb)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [differenceQuotient]
  ring

/-- **The weak derivative of `P(s, ·, z)` in the pole** (fixed `(z, s)`, `s > 0`; by (E.3)):
`∫ P(s, x, z) c ∂_{x_i}ψ(x, s) dx = -∫ ∂_{x_i}P(s, x, z) c ψ(x, s) dx`. -/
theorem integral_green_mul_deriv (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d)
    (z : Vec d) {s : ℝ} (hs : 0 < s) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (c : ℝ) :
    ∫ x, green u s x z * (c * fderiv ℝ ψ (x, s) (unitVector i, 0)) =
      -∫ x, gradX u s x z i * (c * ψ (x, s)) := by
  obtain ⟨-, -, h3⟩ := hasWeakGradient_gradY hE hs z i
  have hsl := (slice_support (U := univ) (J := univ) hψc (by simp) s).1
  have hψs : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec d => ψ (w, s)) :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have h := h3 (fun w => ψ (w, s)) ⟨hψs, hsl, subset_univ _⟩
  simp only [Measure.restrict_univ] at h
  have e1 : (fun x => green u s x z * (c * fderiv ℝ ψ (x, s) (unitVector i, 0))) =
      fun x => c * (green u s z x * coordinateDerivative i (fun w => ψ (w, s)) x) := by
    funext x
    rw [green_symm (fun y => (hE y).isGreenColumn) hs x z, coordinateDerivative,
      fderiv_slice hψ x s]
    ring
  have e2 : (fun x => gradX u s x z i * (c * ψ (x, s))) =
      fun x => c * (gradY u s z x i * ψ (x, s)) := by
    funext x
    simp only [gradX]
    ring
  rw [e1, e2, integral_const_mul, integral_const_mul, h]
  ring

/-! ### Difference quotients of a test -/

/-- `|D_h^{x_i}ψ(·, s)| ≤ L`, `L` a bound of `‖Dψ‖`. -/
theorem abs_differenceQuotient_le {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {L : ℝ}
    (hL : ∀ q, ‖fderiv ℝ ψ q‖ ≤ L) (i : Fin d) (h : ℝ) (x : Vec d) (s : ℝ) :
    |differenceQuotient i h (fun w => ψ (w, s)) x| ≤ L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  rcases eq_or_ne h 0 with rfl | hh
  · simp [differenceQuotient, hL0]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun q _ => (hψ.differentiable (by simp) q)) (fun q _ => hL q) convex_univ
    (mem_univ (x, s)) (mem_univ (x + h • unitVector i, s))
  have hn : ‖((x + h • unitVector i, s) : Vec d × ℝ) - (x, s)‖ ≤ |h| := by
    rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self, Prod.norm_def, norm_zero]
    refine max_le ?_ (abs_nonneg h)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg h) ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    simp only [unitVector, Pi.single_apply]
    split_ifs <;> simp
  rw [differenceQuotient, abs_div, div_le_iff₀ (abs_pos.2 hh)]
  rw [Real.norm_eq_abs] at hmv
  calc _ ≤ L * ‖((x + h • unitVector i, s) : Vec d × ℝ) - (x, s)‖ := hmv
    _ ≤ L * |h| := mul_le_mul_of_nonneg_left hn hL0

/-- `D_{h_n}^{x_i}ψ(·, s)(x) → ∂_{x_i}ψ(x, s)` along `h_n → 0`, `h_n ≠ 0`. -/
theorem tendsto_differenceQuotient {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d)
    {h : ℕ → ℝ} (hh : ∀ n, h n ≠ 0) (hlim : Tendsto h atTop (𝓝 0)) (x : Vec d) (s : ℝ) :
    Tendsto (fun n => differenceQuotient i (h n) (fun w => ψ (w, s)) x) atTop
      (𝓝 (fderiv ℝ ψ (x, s) (unitVector i, 0))) := by
  have hline : HasDerivAt (fun τ : ℝ => ((x + τ • unitVector i, s) : Vec d × ℝ))
      ((unitVector i, 0) : Vec d × ℝ) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => x + τ • unitVector i) (unitVector i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
    exact h1.prodMk (hasDerivAt_const 0 s)
  have hD : HasDerivAt (fun τ : ℝ => ψ (x + τ • unitVector i, s))
      (fderiv ℝ ψ (x, s) (unitVector i, 0)) 0 := by
    have hf := (hψ.differentiable (by simp) (x, s)).hasFDerivAt
    have hf' : HasFDerivAt ψ (fderiv ℝ ψ (x, s))
        ((x + (0 : ℝ) • unitVector i, s) : Vec d × ℝ) := by simpa using hf
    exact hf'.comp_hasDerivAt 0 hline
  have hslope := hD.tendsto_slope_zero
  have hn : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hh⟩
  refine (hslope.comp hn).congr fun n => ?_
  simp only [Function.comp_apply, differenceQuotient, zero_add, zero_smul, add_zero, smul_eq_mul]
  ring

end PropositionE1

end QSH
